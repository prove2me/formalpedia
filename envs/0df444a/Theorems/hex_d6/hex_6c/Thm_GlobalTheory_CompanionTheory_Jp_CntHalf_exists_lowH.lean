-- Prove2me | Theorems.hex_d6.hex_6c.Thm_GlobalTheory_CompanionTheory_Jp_CntHalf_exists_lowH
-- name    : GlobalTheory.CompanionTheory.Jp.CntHalf.exists_lowH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:41.845032+00:00
-- url     : https://prove2.me/theorems/d66c77a2-ed7c-5b01-aa74-26eb5ce1e601
-- title:
--   Cnt Half: exists low H
-- statement:
--   The Cnt Half construction uses the exists low H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardFixedLowerRightBlock.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardFixedLowerRightBlock.lean#L26-L51

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CntHalf
variable {k : Type} [Field k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.CntHalf.exists_lowH (M : Matrix (Fin n) (Ix n) k) (hM : M.rank = n) : ∃ g : GL (Ix n) k, lowH g = M := by sorry
