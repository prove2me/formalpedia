-- Prove2me | Theorems.hex_d1.hex_25.Thm_GlobalTheory_tendsto_sum_Icc_inv_residue_cot
-- name    : GlobalTheory.tendsto_sum_Icc_inv_residue_cot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:20.044924+00:00
-- url     : https://prove2.me/theorems/d1251902-80d2-4f41-b4a4-1ce26bea5a0e
-- title:
--   Global Theory: tendsto sum Icc inv residue cot
-- statement:
--   The Global Theory construction uses the tendsto sum Icc inv residue cot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSumIccInvResidueCot.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSumIccInvResidueCot.lean#L26-L49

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

theorem GlobalTheory.tendsto_sum_Icc_inv_residue_cot :
    ∀ (L : ℕ) (z : ℂ) (r : ℕ), 0 < L → 0 < z.im →
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N:ℤ)) N, (z + r + n * L)⁻¹) atTop
        (𝓝 (π / L * Complex.cot (π * ((z + r) / L)))) := by sorry
