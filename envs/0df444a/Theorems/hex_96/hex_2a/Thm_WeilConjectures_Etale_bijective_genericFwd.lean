-- Prove2me | Theorems.hex_96.hex_2a.Thm_WeilConjectures_Etale_bijective_genericFwd
-- name    : WeilConjectures.Etale.bijective_genericFwd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:07.055995+00:00
-- url     : https://prove2.me/theorems/962a53be-5e02-58e1-8add-b7519550db61
-- title:
--   $R_1[1/\pi]\to S[1/\pi]$ is bijective
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. If $e\neq0$, `genericFwd` $:R_1[1/\pi]\to S[1/\pi]$ is bijective.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

theorem WeilConjectures.Etale.bijective_genericFwd (he : e ≠ 0) :
    Function.Bijective (genericFwd π πB e d w hw) := by sorry
