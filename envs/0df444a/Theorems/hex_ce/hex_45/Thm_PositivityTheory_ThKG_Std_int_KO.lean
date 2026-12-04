-- Prove2me | Theorems.hex_ce.hex_45.Thm_PositivityTheory_ThKG_Std_int_KO
-- name    : PositivityTheory.ThKG.Std.int_KO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:21.644223+00:00
-- url     : https://prove2.me/theorems/ce4505b3-7fe9-5c06-8af1-df05f8b9066e
-- title:
--   Std: int KO
-- statement:
--   The Std construction uses the int KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SmallFSing.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SmallFSing.lean#L69-L71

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

theorem PositivityTheory.ThKG.Std.int_KO (A : ℂ) : ∫ g, (KO k (Fin n) : Set _).indicator (fun _ => A) g ∂haarVol (KO k (Fin n)) = A := by sorry
