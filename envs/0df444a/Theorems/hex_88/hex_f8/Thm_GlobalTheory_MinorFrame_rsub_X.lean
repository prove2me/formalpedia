-- Prove2me | Theorems.hex_88.hex_f8.Thm_GlobalTheory_MinorFrame_rsub_X
-- name    : GlobalTheory.MinorFrame.rsub_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:55:59.237181+00:00
-- url     : https://prove2.me/theorems/88f8133a-809a-48c6-a7e3-a0e660bcb194
-- title:
--   Minor Frame: rsub X
-- statement:
--   The Minor Frame construction uses the rsub X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGNeZero.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetGNeZero.lean#L13-L14

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_82.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.MinorFrame

theorem GlobalTheory.MinorFrame.rsub_X {σ σ' : Type} [Fintype σ'] (M : Matrix σ' σ ℂ) (v : σ) :
    rsub M (X v) = ∑ w, C (M w v) * X w := by sorry
