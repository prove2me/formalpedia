-- Prove2me | Theorems.hex_73.hex_05.Thm_GlobalTheory_KummerEisensteinGalois_RowFibre_sum_range_perm
-- name    : GlobalTheory.KummerEisensteinGalois.RowFibre.sum_range_perm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:37.006924+00:00
-- url     : https://prove2.me/theorems/7305865e-8f9d-5003-85e6-2d9ee73aefcf
-- title:
--   Row Fibre: sum range perm
-- statement:
--   The Row Fibre construction uses the sum range perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedEisensteinFxSumRowLiftsDistribution.lean#L59-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedEisensteinFxSumRowLiftsDistribution.lean#L59-L91

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
import Definitions.hex_08.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GlobalTheory.KummerEisensteinGalois
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.RowFibre

theorem GlobalTheory.KummerEisensteinGalois.RowFibre.sum_range_perm {α : Type*} [AddCommMonoid α] (p : ℕ) [hp : Fact p.Prime] (H : ℤ → α)
    (hH : ∀ t, H t = H (t % p)) (c e : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ∑ s ∈ range p, H (c * ((s : ℤ) + e)) = ∑ k ∈ range p, H k := by sorry
