-- Prove2me | Theorems.hex_d9.hex_02.Thm_WeilConjectures_Etale_one_tmul_uniformizer_mem_of_isMaximal
-- name    : WeilConjectures.Etale.one_tmul_uniformizer_mem_of_isMaximal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:41.786157+00:00
-- url     : https://prove2.me/theorems/d9027d6a-0eec-5ecc-8d7a-e741b0545fa2
-- title:
--   $1\otimes\pi_B$ lies in every maximal ideal of $S$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Let $B$ be local with maximal ideal $(\pi_B)$ and $e,d>0$. Then $1\otimes\pi_B$ lies in every maximal ideal of $S$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
  (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB}) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
  (hw : algebraMap A B π = w * πB ^ e)
include hπB he hd

theorem WeilConjectures.Etale.one_tmul_uniformizer_mem_of_isMaximal
    (Q : Ideal (letI := (adjoinRootPowMap π e d).toAlgebra
      letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))))
    [Q.IsMaximal] :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    (1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ[AdjoinRoot (X ^ e - C π)]
      AdjoinRoot.of (X ^ e - C (w : B)) πB ∈ Q := by sorry
