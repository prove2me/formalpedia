-- Prove2me | Theorems.hex_65.hex_a2.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_aeval_map_int_31ef9090dcc4
-- name    : P2M_ChowFormHeightComparison__GenericDenseBound_aeval_map_int_31ef9090dcc4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:40.914839+00:00
-- url     : https://prove2.me/theorems/65a2f975-df10-515d-8048-3f5b663f17ab
-- title:
--   P2 M Chow Form Height Comparison  Generic Dense Bound aeval map int 31ef9090dcc4: P2 M Chow Form Height Comparison  Generic Dense Bound aeval map int 31ef9090dcc4
-- statement:
--   The P2 M Chow Form Height Comparison  Generic Dense Bound aeval map int 31ef9090dcc4 construction uses the P2 M Chow Form Height Comparison  Generic Dense Bound aeval map int 31ef9090dcc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L74-L79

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

theorem P2M_ChowFormHeightComparison__GenericDenseBound_aeval_map_int_31ef9090dcc4 {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] (z : Fin n → A) (g : MvPolynomial (Fin n) ℤ) :
    aeval z (map (Int.castRingHom ℚ) g) = aeval z g := by sorry

alias «ChowFormHeightComparison₂».«GenericDenseBound».«aeval_map_int» := P2M_ChowFormHeightComparison__GenericDenseBound_aeval_map_int_31ef9090dcc4
