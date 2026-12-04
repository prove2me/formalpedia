-- Prove2me | Theorems.hex_66.hex_a3.Thm_P2M_PositivityTheory_ThKG_Std_pRam__low_9494e1c91e2d
-- name    : P2M_PositivityTheory_ThKG_Std_pRam__low_9494e1c91e2d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:22.418618+00:00
-- url     : https://prove2.me/theorems/66a368d8-77bc-58e0-a798-317db3e8347b
-- title:
--   P2 M Positivity Theory Th KG Std p Ram  low 9494e1c91e2d: P2 M Positivity Theory Th KG Std p Ram  low 9494e1c91e2d
-- statement:
--   The P2 M Positivity Theory Th KG Std p Ram  low 9494e1c91e2d construction uses the P2 M Positivity Theory Th KG Std p Ram  low 9494e1c91e2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SmallFSing.lean#L151-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SmallFSing.lean#L151-L166

import Definitions.hex_59.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SplitProd
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Definitions.hex_81.hex_2b.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SmallFSing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix MeasureTheory ValuativeRel Topology GlobalTheory.SplitFlip GlobalTheory.SplitWeil PositivityTheory.ThK.SplitLoc
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n d a a' : ℕ} {ν α β : kˣ →* ℂˣ} {ϖ : kˣ} {c : ℕ}
variable [MeasurableSpace k] [BorelSpace k]
open Classical

theorem P2M_PositivityTheory_ThKG_Std_pRam__low_9494e1c91e2d (y : Matrix (Fin a') (Fin a) k) : pRam' a a' ν α (std ν ϖ c (eB a a')) (low y) =
    if ∀ i j, valuation k (y i j) ≤ valuation k ((ϖ : k) ^ c) then 1 else 0 := by sorry

alias «PositivityTheory».«ThKG».«Std».«pRam'_low» := P2M_PositivityTheory_ThKG_Std_pRam__low_9494e1c91e2d
