-- Prove2me | Theorems.hex_8d.hex_b9.Thm_UpperTheory_TNZ_Grp_step_spCount_alt
-- name    : UpperTheory.TNZ.Grp.step_spCount_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:56:29.92708+00:00
-- url     : https://prove2.me/theorems/8db9b38d-d9de-5d5d-ab07-cc71d8f34c9c
-- title:
--   Grp: step sp Count alt
-- statement:
--   The Grp construction uses the step sp Count alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPSpCount.lean#L27-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPSpCount.lean#L27-L87

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Definitions.hex_6a.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroSDefs
import Definitions.hex_57.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LitAut
import Definitions.hex_fd.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroPSpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
open P_spCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open scoped Classical
set_option maxHeartbeats 800000

theorem UpperTheory.TNZ.Grp.step_spCount_alt {n : ℕ} (G : Grp k n) : G.Step_spCount_alt := by sorry
