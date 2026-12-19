-- Prove2me | Theorems.hex_61.hex_7a.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_norm_sq_mixedToEuclidean
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.norm_sq_mixedToEuclidean
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:48:57.325327+00:00
-- url     : https://prove2.me/theorems/617a2d59-ff35-564f-b14c-62b2cbb253f9
-- title:
--   Poisson Summation Adelic: norm sq mixed To Euclidean
-- statement:
--   The Poisson Summation Adelic construction uses the norm sq mixed To Euclidean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ToRHomeomorphMixedSpace.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ToRHomeomorphMixedSpace.lean#L25-L32

import Definitions.hex_56.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_Imports
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_3e.hex_3b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ToRHomeomorphMixedSpace
import Theorems.hex_b1.hex_42.Thm_Formalism_L2_Indef_IndefLink2_toR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory GroundTheory.Global
open scoped FourierTransform Matrix Classical
open GlobalTheory.CuspRep
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.norm_sq_mixedToEuclidean (u : mixedSpace F) :
    ‖mixedToEuclidean F u‖ ^ 2 = ∑ v, (toR F u v) ^ 2 := by sorry
