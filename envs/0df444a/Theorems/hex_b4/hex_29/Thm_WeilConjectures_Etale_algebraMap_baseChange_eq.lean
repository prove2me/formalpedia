-- Prove2me | Theorems.hex_b4.hex_29.Thm_WeilConjectures_Etale_algebraMap_baseChange_eq
-- name    : WeilConjectures.Etale.algebraMap_baseChange_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:36.877747+00:00
-- url     : https://prove2.me/theorems/b42997fe-4312-5348-af4f-acdf656e6725
-- title:
--   The structure map $A\to S$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. For $a\in A$, the image of $a$ in $S$ is $1\otimes(\text{image of }a\text{ in }B')$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct IsLocalRing

theorem WeilConjectures.Etale.algebraMap_baseChange_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    ∀ a : A, algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
        AdjoinRoot (X ^ e - C (w : B))) a =
      (1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ
        algebraMap B (AdjoinRoot (X ^ e - C (w : B))) (algebraMap A B a) := by sorry
