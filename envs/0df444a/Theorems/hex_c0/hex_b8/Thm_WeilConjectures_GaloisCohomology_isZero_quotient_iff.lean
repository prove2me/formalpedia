-- Prove2me | Theorems.hex_c0.hex_b8.Thm_WeilConjectures_GaloisCohomology_isZero_quotient_iff
-- name    : WeilConjectures.GaloisCohomology.isZero_quotient_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:52.684795+00:00
-- url     : https://prove2.me/theorems/c0b8d161-80e1-5d6e-b59f-64b7021c6f29
-- title:
--   Cohomology of the quotient on invariant units is that of the fixed field
-- statement:
--   Let $E/F$ be finite Galois with group $G$ and $H\trianglelefteq G$ a normal subgroup. For every $n$, the cohomology $H^n(G/H,(E^\times)^H)$ vanishes if and only if $H^n(\operatorname{Aut}_F(E^H),(E^H)^\times)$ does.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory Limits Additive Rep
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem WeilConjectures.GaloisCohomology.isZero_quotient_iff [FiniteDimensional F E] [IsGalois F E] (H : Subgroup Gal(E/F))
    [H.Normal] (n : ℕ) :
    IsZero (groupCohomology ((Rep.ofAlgebraAutOnUnits F E).quotientToInvariants H) n) ↔
      IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F (IntermediateField.fixedField H)) n) := by sorry
