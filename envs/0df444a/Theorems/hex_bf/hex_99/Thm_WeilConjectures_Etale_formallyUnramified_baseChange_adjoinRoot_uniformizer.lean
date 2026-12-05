-- Prove2me | Theorems.hex_bf.hex_99.Thm_WeilConjectures_Etale_formallyUnramified_baseChange_adjoinRoot_uniformizer
-- name    : WeilConjectures.Etale.formallyUnramified_baseChange_adjoinRoot_uniformizer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:56:55.79514+00:00
-- url     : https://prove2.me/theorems/bf9953bd-9613-51e6-b4d1-ec4f109009d1
-- title:
--   $B'$ is formally unramified over $A_1$, and so are its base changes
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Let $A\to B$ be a local map of local rings, $B$ essentially of finite type over $A$ with maximal ideal $(\pi_B)$, $e$ invertible in $B$, separable residue field extension, and $A_2$ an $A_1$-algebra. Then $B'$ is formally unramified over $A_1$, and $A_2\otimes_{A_1}B'$ is formally unramified over $A_2$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.3 (tag 09EQ), p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing Polynomial TensorProduct KaehlerDifferential

theorem WeilConjectures.Etale.formallyUnramified_baseChange_adjoinRoot_uniformizer
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Algebra.EssFiniteType A B]
    (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (e : ℕ) (he : IsUnit (e : B)) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (A₂ : Type*) [CommRing A₂] [Algebra (AdjoinRoot (X ^ e - C π)) A₂] :
    let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Algebra.FormallyUnramified (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) ∧
      Algebra.FormallyUnramified A₂ (A₂ ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) := by sorry
