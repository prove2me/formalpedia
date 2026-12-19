-- Prove2me | Theorems.hex_8a.hex_b0.Thm_UpperTheory_TNZ_Grp_step_spOrd_alt
-- name    : UpperTheory.TNZ.Grp.step_spOrd_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:53:37.546734+00:00
-- url     : https://prove2.me/theorems/8ab028d6-bfc8-5663-a75f-ee5534ba24bf
-- title:
--   Grp: step sp Ord alt
-- statement:
--   The Grp construction uses the step sp Ord alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPSpOrd.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TypesNZeroPSpOrd.lean#L19-L36

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_28.hex_01.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpOrd
import Definitions.hex_6a.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroSDefs
import Definitions.hex_57.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LitAut
import Definitions.hex_6b.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TypesNZeroPSpOrd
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
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_spOrd GlobalTheory.LocGL.SupportRing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem UpperTheory.TNZ.Grp.step_spOrd_alt : _root_.UpperTheory.TNZ.Grp.Step_spOrd_alt (k := k) (n := n) := by sorry
