-- Prove2me | Theorems.hex_7b.hex_42.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_continuous_gP
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.continuous_gP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:02:03.537302+00:00
-- url     : https://prove2.me/theorems/7b42de05-7f55-52d6-b95f-f19b58ee2a41
-- title:
--   Poisson Summation Adelic: continuous g P
-- statement:
--   The Poisson Summation Adelic construction uses the continuous g P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/IsProbabilityMeasureComplexPart.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/IsProbabilityMeasureComplexPart.lean#L24-L26

import Definitions.hex_56.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_Imports
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_13.hex_39.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsProbabilityMeasureComplexPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory GroundTheory.Global Complex
open scoped Classical FourierTransform
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.continuous_gP : Continuous fun p : ℝ × ℝ => gP p.1 p.2 := by sorry
