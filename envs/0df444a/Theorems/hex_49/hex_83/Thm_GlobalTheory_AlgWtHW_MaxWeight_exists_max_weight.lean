-- Prove2me | Theorems.hex_49.hex_83.Thm_GlobalTheory_AlgWtHW_MaxWeight_exists_max_weight
-- name    : GlobalTheory.AlgWtHW.MaxWeight.exists_max_weight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:35.095045+00:00
-- url     : https://prove2.me/theorems/4983e58b-eeaa-47ff-9561-a8cf5abd9acc
-- title:
--   Max Weight: exists max weight
-- statement:
--   The Max Weight construction uses the exists max weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightMaximizingWeightedSum.lean#L42-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightMaximizingWeightedSum.lean#L42-L69

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_d8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightMaximizingWeightedSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.MaxWeight

theorem GlobalTheory.AlgWtHW.MaxWeight.exists_max_weight : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ) (μ₀ : Fin n → ℤ), IsWt Φ μ₀ →
    ∃ μ : Fin n → ℤ, IsWt Φ μ ∧ ∀ ν : Fin n → ℤ, IsWt Φ ν →
      ∑ i : Fin n, ((n : ℤ) - ((i : ℕ) : ℤ)) * ν i ≤ ∑ i : Fin n, ((n : ℤ) - ((i : ℕ) : ℤ)) * μ i := by sorry
