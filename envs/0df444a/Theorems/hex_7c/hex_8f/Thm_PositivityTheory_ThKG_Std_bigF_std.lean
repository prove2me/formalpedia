-- Prove2me | Theorems.hex_7c.hex_8f.Thm_PositivityTheory_ThKG_Std_bigF_std
-- name    : PositivityTheory.ThKG.Std.bigF_std
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:39.564992+00:00
-- url     : https://prove2.me/theorems/7c8f6b14-5e22-5caa-a0f7-368c1161c3f5
-- title:
--   Std: big F std
-- statement:
--   The Std construction uses the big F std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SmallFSing.lean#L85-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/SmallFSing.lean#L85-L103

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

theorem PositivityTheory.ThKG.Std.bigF_std (hϖ : IsUnif ϖ) {e : Fin n → Fin d} {Y : Matrix (Fin n) (Fin d) k} (hY : Y.submatrix id e = 1) :
    bigF (haarVol (KO k (Fin n))) ϖ ν (std ν ϖ c e) Y = if InR ϖ c e Y then 1 else 0 := by sorry
