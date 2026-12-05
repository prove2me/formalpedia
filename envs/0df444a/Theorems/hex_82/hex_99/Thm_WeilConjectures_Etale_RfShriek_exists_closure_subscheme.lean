-- Prove2me | Theorems.hex_82.hex_99.Thm_WeilConjectures_Etale_RfShriek_exists_closure_subscheme
-- name    : WeilConjectures.Etale.RfShriek.exists_closure_subscheme
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:19.778886+00:00
-- url     : https://prove2.me/theorems/8299b376-2695-51b5-bf56-71ead723620f
-- title:
--   The closure of an open subscheme is a closed subscheme of the same dimension
-- statement:
--   Let $j:U\to P$ be an open immersion and $g:P\to\operatorname{Spec}K$ locally of finite type (universe $0$). There is a closed immersion $\iota:Z\to P$ whose image contains $j(U)$ with $\dim Z\le\dim U$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.exists_closure_subscheme {K : Type} [Field K] {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ P) (_ : IsClosedImmersion ι),
      Set.range j.base ⊆ Set.range ι.base ∧ topologicalKrullDim Z ≤ topologicalKrullDim U := by sorry
