-- Prove2me | Theorems.hex_51.hex_fd.Thm_GlobalTheory_trace_pow_eq_sum_smul_coeff_charpolyRev_pow
-- name    : GlobalTheory.trace_pow_eq_sum_smul_coeff_charpolyRev_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:57.994503+00:00
-- url     : https://prove2.me/theorems/51fdd0f0-cdbb-5ecd-b719-a64ae60a648c
-- title:
--   Global Theory: trace pow eq sum smul coeff charpoly Rev pow
-- statement:
--   The Global Theory construction uses the trace pow eq sum smul coeff charpoly Rev pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowEqSumSmulCoeffCharpolyRevPow.lean#L105-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowEqSumSmulCoeffCharpolyRevPow.lean#L105-L137

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMulCoeffCharpolyRev
import Definitions.hex_34.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEqSumSmulCoeffCharpolyRevPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory
open LogTrace

theorem GlobalTheory.trace_pow_eq_sum_smul_coeff_charpolyRev_pow :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℕ → ℝ, ∀ (S : Type) [CommRing S] [Algebra ℝ S] (N : ℕ)
      (L : Matrix (Fin N) (Fin N) S),
      ∑ k ∈ Finset.range (n + 1), c k • ((Matrix.charpolyRev (-L)) ^ k).coeff n = (L ^ n).trace := by sorry
