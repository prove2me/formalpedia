-- Prove2me | Theorems.hex_c6.hex_8f.Thm_GlobalTheory_HermOpBound_norm_single_le
-- name    : GlobalTheory.HermOpBound.norm_single_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:03.26771+00:00
-- url     : https://prove2.me/theorems/c68f1d7d-d005-5580-916b-bd59b8619a77
-- title:
--   Herm Op Bound: norm single le
-- statement:
--   The Herm Op Bound construction uses the norm single le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L23-L25

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound

theorem GlobalTheory.HermOpBound.norm_single_le {n : ℕ} (a : Fin n) : ‖(Pi.single a (1:ℂ) : Fin n → ℂ)‖ ≤ 1 := by sorry
