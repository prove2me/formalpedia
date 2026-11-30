-- Prove2me | Theorems.hex_69.hex_d9.Thm_GlobalTheory_GaugeSubLoc_isClosed_algSub
-- name    : GlobalTheory.GaugeSubLoc.isClosed_algSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:46.969357+00:00
-- url     : https://prove2.me/theorems/69d94d5b-dd19-410f-97ca-14fb62c887e8
-- title:
--   Gauge Sub Loc: is Closed alg Sub
-- statement:
--   The Gauge Sub Loc construction uses the is Closed alg Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvSubOneMem.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvSubOneMem.lean#L65-L69

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubLoc
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.GaugeSubLoc.isClosed_algSub (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) : IsClosed (algSub ε A hA : Set (Formalism.REAL.UJ ε)) := by sorry
