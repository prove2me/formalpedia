-- Prove2me | Theorems.hex_db.hex_57.Thm_GlobalTheory_T_contDiffOn_extTrace_of_isPosFrame
-- name    : GlobalTheory.T.contDiffOn_extTrace_of_isPosFrame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:23:16.523366+00:00
-- url     : https://prove2.me/theorems/db571123-db9c-5eac-8ba5-0c2c214d4256
-- title:
--   T: cont Diff On ext Trace of is Pos Frame
-- statement:
--   The T construction uses the cont Diff On ext Trace of is Pos Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnExtTraceStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnExtTraceStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.contDiffOn_extTrace_of_isPosFrame : ∀ {n : ℕ} {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set (V n)} {H : V n → Matrix (m ⊕ l) (m ⊕ l) ℂ}, IsPosFrame U H → ∀ ξ η : V n, ContDiffOn ℝ ∞ (fun v => extTrace H v ξ η) U := by sorry
