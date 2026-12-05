-- Prove2me | Theorems.hex_a9.hex_e1.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootUniformizerMap
-- name    : WeilConjectures.Etale.isScalarTower_adjoinRootUniformizerMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:55.582206+00:00
-- url     : https://prove2.me/theorems/a9e1ff94-464d-584b-961d-6e29e59b284b
-- title:
--   $A\to A_1\to B'$ is a scalar tower
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. With the $A_1$-algebra structure on $B'$ given by `adjoinRootUniformizerMap`, $A\to A_1\to B'$ is a scalar tower.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

theorem WeilConjectures.Etale.isScalarTower_adjoinRootUniformizerMap :
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := by sorry
