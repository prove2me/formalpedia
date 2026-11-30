-- Prove2me | Theorems.hex_54.hex_34.Thm_GroundTheory_Arith_SchemeCoh_finite_of_semilinear
-- name    : GroundTheory.Arith.SchemeCoh.finite_of_semilinear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:07:41.131091+00:00
-- url     : https://prove2.me/theorems/543456d7-4b2c-4722-bc71-815e2be72509
-- title:
--   Scheme Coh: finite of semilinear
-- statement:
--   The Scheme Coh construction uses the finite of semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L14-L37

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section

theorem GroundTheory.Arith.SchemeCoh.finite_of_semilinear {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R' M'] (σ : R →+* R') (hσ : Function.Surjective σ)
    (e : M ≃+ M') (he : ∀ (r : R) (m : M), e (r • m) = σ r • e m) [Module.Finite R' M'] :
    Module.Finite R M := by sorry
