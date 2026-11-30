-- Prove2me | Theorems.hex_d3.hex_cd.Thm_GlobalTheory_T_phi_pull_base_comm
-- name    : GlobalTheory.T.phi_pull_base_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:10.726159+00:00
-- url     : https://prove2.me/theorems/d3cd0db7-1307-5dd5-83bb-0b30d227ccf9
-- title:
--   T: phi pull base comm
-- statement:
--   The T construction uses the phi pull base comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhiPullBaseCommStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhiPullBaseCommStatement.lean#L10-L11

import Mathlib
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseComm
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.phi_pull_base_comm : ∀ {n : ℕ} (a : Fin n → ℂ) (y : Ext (n + n)), phi (pullBaseL a y) = pullBaseL a (phi y) := by sorry
