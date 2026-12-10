-- Prove2me | Theorems.hex_9a.hex_19.Thm_GlobalTheory_LiftSys_exists_semilinear_lift_of_projective
-- name    : GlobalTheory.LiftSys.exists_semilinear_lift_of_projective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:12:07.128397+00:00
-- url     : https://prove2.me/theorems/9a19dfd8-f74c-523e-ac21-d5dc2e4fc69b
-- title:
--   Lift Sys: exists semilinear lift of projective
-- statement:
--   The Lift Sys construction uses the exists semilinear lift of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearLiftOfProjective.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearLiftOfProjective.lean#L11-L60

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_f7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearLiftOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LiftSys

theorem GlobalTheory.LiftSys.exists_semilinear_lift_of_projective : ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (π : R →+* R₀), Function.Surjective π → ∀ (P : Type) [AddCommGroup P] [Module R₀ P], Module.Projective R₀ P → ∀ (M M' : Type) [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (W : Submodule R M), (∀ r, π r = 0 → ∀ m ∈ W, r • m = 0) → ∀ (q : M →ₗ[R] M') (v : P →+ M'), (∀ r w, v (π r • w) = r • v w) → (∀ w, ∃ m ∈ W, q m = v w) → ∃ u : P →+ M, (∀ r w, u (π r • w) = r • u w) ∧ (∀ w, u w ∈ W) ∧ ∀ w, q (u w) = v w := by sorry
