-- Prove2me | Theorems.hex_a1.hex_9f.Thm_WeilConjectures_Etale_genericInv_compat
-- name    : WeilConjectures.Etale.genericInv_compat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:32:38.430028+00:00
-- url     : https://prove2.me/theorems/a19f93a1-9cb9-5f4c-a639-b61e542eb377
-- title:
--   The two maps to $R_1[1/\pi]$ agree on $A_1$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Given $\pi_B$ invertible in $R_1[1/\pi]$ (hypothesis `hπB`), `genericInvO₁` composed with `adjoinRootPowMap` equals `genericInvB'` composed with `adjoinRootUniformizerMap`.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_7f.Def_WeilConjectures_Etale_BijectiveGenericFwdDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

theorem WeilConjectures.Etale.genericInv_compat (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    (genericInvO₁ π e d).comp (adjoinRootPowMap π e d) =
      (genericInvB' π πB e d w hw hπB).comp (adjoinRootUniformizerMap π πB e w hw) := by sorry
