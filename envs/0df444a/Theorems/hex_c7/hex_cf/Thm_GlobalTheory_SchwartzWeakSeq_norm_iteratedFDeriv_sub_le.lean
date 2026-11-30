-- Prove2me | Theorems.hex_c7.hex_cf.Thm_GlobalTheory_SchwartzWeakSeq_norm_iteratedFDeriv_sub_le
-- name    : GlobalTheory.SchwartzWeakSeq.norm_iteratedFDeriv_sub_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:04:47.80949+00:00
-- url     : https://prove2.me/theorems/c7cf0def-7559-53b3-ba0c-835f460bafc9
-- title:
--   Schwartz Weak Seq: norm iterated FDeriv sub le
-- statement:
--   The Schwartz Weak Seq construction uses the norm iterated FDeriv sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakBoundedSchwartzTendsto.lean#L31-L43

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq

theorem GlobalTheory.SchwartzWeakSeq.norm_iteratedFDeriv_sub_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : SchwartzMap V ℂ) (n : ℕ) (x y : V) :
    ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y‖ ≤
      SchwartzMap.seminorm ℂ 0 (n + 1) g * ‖x - y‖ := by sorry
