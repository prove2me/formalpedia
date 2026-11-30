-- Prove2me | Theorems.hex_be.hex_cb.Thm_GlobalTheory_FlagMeas_CompactAlg_finrank_skewPart
-- name    : GlobalTheory.FlagMeas.CompactAlg.finrank_skewPart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:24:30.331943+00:00
-- url     : https://prove2.me/theorems/becbd353-c2bf-5e5b-96ba-8a96f872440a
-- title:
--   Compact Alg: finrank skew Part
-- statement:
--   The Compact Alg construction uses the finrank skew Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L49-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L49-L88

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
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
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.CompactAlg.finrank_skewPart (B : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (hB : ∀ X ∈ B, Xᴴ ∈ B) :
    Module.finrank ℝ (skewPart B) = Module.finrank ℂ B := by sorry
