-- Prove2me | Theorems.hex_af.hex_fc.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootPowMap
-- name    : WeilConjectures.Etale.isScalarTower_adjoinRootPowMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:34.368666+00:00
-- url     : https://prove2.me/theorems/affce97a-0cff-51bd-9957-d746e68816a8
-- title:
--   $A\to A_1\to O_1$ is a scalar tower
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. With the $A_1$-algebra structure on $O_1$ given by `adjoinRootPowMap`, $A\to A_1\to O_1$ is a scalar tower.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

theorem WeilConjectures.Etale.isScalarTower_adjoinRootPowMap :
    letI := (adjoinRootPowMap π e d).toAlgebra
    IsScalarTower A (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)) := by sorry
