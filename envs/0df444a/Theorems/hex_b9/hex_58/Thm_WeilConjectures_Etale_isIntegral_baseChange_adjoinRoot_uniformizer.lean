-- Prove2me | Theorems.hex_b9.hex_58.Thm_WeilConjectures_Etale_isIntegral_baseChange_adjoinRoot_uniformizer
-- name    : WeilConjectures.Etale.isIntegral_baseChange_adjoinRoot_uniformizer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:49.935268+00:00
-- url     : https://prove2.me/theorems/b9580df2-55b7-5226-9c6b-6fa05722bc99
-- title:
--   $S$ is integral over $B$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. For $e,d>0$, every element of $S$ is integral over $B$ (through $b\mapsto1\otimes b$).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct

theorem WeilConjectures.Etale.isIntegral_baseChange_adjoinRoot_uniformizer
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    ∀ z : AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B)),
      letI := ((Algebra.TensorProduct.includeRight (R := AdjoinRoot (X ^ e - C π))
        (A := AdjoinRoot (X ^ (e * d) - C π)) (B := AdjoinRoot (X ^ e - C (w : B)))).toRingHom.comp
        (algebraMap B (AdjoinRoot (X ^ e - C (w : B))))).toAlgebra
      IsIntegral B z := by sorry
