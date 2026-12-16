-- Prove2me | Theorems.hex_70.hex_ec.Thm_GlobalTheory_LogDescent_mem_logDom_of_mem_ball
-- name    : GlobalTheory.LogDescent.mem_logDom_of_mem_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:24:06.14197+00:00
-- url     : https://prove2.me/theorems/70ec0ee0-fc66-5602-a2a3-8f699b306233
-- title:
--   Log Descent: mem log Dom of mem ball
-- statement:
--   The Log Descent construction uses the mem log Dom of mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L18-L27

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bb.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicDescentPunctPolydiscLogCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDescent
open Complex Topology

theorem GlobalTheory.LogDescent.mem_logDom_of_mem_ball {n a : ℕ} {ρ : ℝ} (hρ1 : ρ ≤ 1) (s : Fin n → ℂ)
    (hs : logExp a s ∈ Metric.ball (0 : Fin n → ℂ) ρ) : s ∈ logDom n a := by sorry
