-- Prove2me | Theorems.hex_82.hex_34.Thm_WeilConjectures_Etale_isUnramifiedAt_adjoinRoot_uniformizer
-- name    : WeilConjectures.Etale.isUnramifiedAt_adjoinRoot_uniformizer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:50.403432+00:00
-- url     : https://prove2.me/theorems/8234aaf4-e2c5-5360-ab8a-632829f3716a
-- title:
--   $B'$ is unramified over $A_1$ at its maximal ideals
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Under the same hypotheses on $A\to B$, $B'$ is unramified over $A_1$ at every maximal ideal.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing Polynomial

theorem WeilConjectures.Etale.isUnramifiedAt_adjoinRoot_uniformizer
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Algebra.EssFiniteType A B]
    (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (e : ℕ) (he : IsUnit (e : B)) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (Q : Ideal (AdjoinRoot (X ^ e - C (w : B)))) [Q.IsMaximal] :
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Algebra.IsUnramifiedAt (AdjoinRoot (X ^ e - C π)) Q := by sorry
