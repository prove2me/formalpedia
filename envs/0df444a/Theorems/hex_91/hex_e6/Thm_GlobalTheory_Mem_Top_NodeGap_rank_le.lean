-- Prove2me | Theorems.hex_91.hex_e6.Thm_GlobalTheory_Mem_Top_NodeGap_rank_le
-- name    : GlobalTheory.Mem.Top.NodeGap.rank_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:27:27.710141+00:00
-- url     : https://prove2.me/theorems/91e6ee19-5dff-4999-92e0-76a4b5746be3
-- title:
--   Node Gap: rank le
-- statement:
--   The Node Gap construction uses the rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyNodeGapGeRankPow.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyNodeGapGeRankPow.lean#L8-L18

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNodeGapGeRankPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top Filter
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.NodeGap

theorem GlobalTheory.Mem.Top.NodeGap.rank_le {s : Scale} {R : Ranks} (h : RankVal s R) (hx : 4 ≤ s.x) : (R.r : ℝ) ≤ s.x ^ 6 := by sorry
