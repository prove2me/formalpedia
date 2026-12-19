-- Prove2me | Theorems.hex_76.hex_5f.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_hasTemperateGrowth_prod
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.hasTemperateGrowth_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:17:36.359136+00:00
-- url     : https://prove2.me/theorems/765f5f21-7b35-5c32-a285-f9dd04f1c81b
-- title:
--   Poisson Summation Adelic: has Temperate Growth prod
-- statement:
--   The Poisson Summation Adelic construction uses the has Temperate Growth prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ToRHomeomorphMixedSpace.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ToRHomeomorphMixedSpace.lean#L56-L67

import Definitions.hex_56.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_Imports
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_3e.hex_3b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ToRHomeomorphMixedSpace
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.hasTemperateGrowth_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, (f i).HasTemperateGrowth) :
    (fun x => ∏ i ∈ s, f i x).HasTemperateGrowth := by sorry
