-- Prove2me | Theorems.hex_59.hex_aa.Thm_GlobalTheory_sum_Icc_inv_add_eq_cotTerm
-- name    : GlobalTheory.sum_Icc_inv_add_eq_cotTerm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:10.16224+00:00
-- url     : https://prove2.me/theorems/59aafecc-3f80-4b38-a24e-2b68e7e30873
-- title:
--   Global Theory: sum Icc inv add eq cot Term
-- statement:
--   The Global Theory construction uses the sum Icc inv add eq cot Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSumIccInvResidueCot.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSumIccInvResidueCot.lean#L7-L24

import Mathlib
import Definitions.hex_db.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccInvResidueCot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open scoped Real
open GlobalTheory

theorem GlobalTheory.sum_Icc_inv_add_eq_cotTerm (w : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N:ℤ)) N, (w + n)⁻¹ =
      1 / w + ∑ j ∈ Finset.range N, (1 / (w - (j + 1)) + 1 / (w + (j + 1))) := by sorry
