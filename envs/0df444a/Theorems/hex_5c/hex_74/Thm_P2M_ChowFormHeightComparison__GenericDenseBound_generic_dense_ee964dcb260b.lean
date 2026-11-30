-- Prove2me | Theorems.hex_5c.hex_74.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_generic_dense_ee964dcb260b
-- name    : P2M_ChowFormHeightComparison__GenericDenseBound_generic_dense_ee964dcb260b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:32:56.938043+00:00
-- url     : https://prove2.me/theorems/5c740e63-3d4e-43c1-8db7-1e5a7e54dffc
-- title:
--   P2 M Chow Form Height Comparison  Generic Dense Bound generic dense ee964dcb260b: P2 M Chow Form Height Comparison  Generic Dense Bound generic dense ee964dcb260b
-- statement:
--   The P2 M Chow Form Height Comparison  Generic Dense Bound generic dense ee964dcb260b construction uses the P2 M Chow Form Height Comparison  Generic Dense Bound generic dense ee964dcb260b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L30-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L30-L52

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound

theorem P2M_ChowFormHeightComparison__GenericDenseBound_generic_dense_ee964dcb260b {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (hP : P.IsPrime) {z₀ : Fin n → ℂ}
    (hz₀ : ∀ g ∈ P, aeval z₀ g = 0) :
    ∃ z : ℕ → Fin n → ℂ, (∀ m g, aeval (z m) g = 0 ↔ g ∈ P) ∧ Tendsto z atTop (𝓝 z₀) := by sorry

alias «ChowFormHeightComparison₂».«GenericDenseBound».«generic_dense» := P2M_ChowFormHeightComparison__GenericDenseBound_generic_dense_ee964dcb260b
