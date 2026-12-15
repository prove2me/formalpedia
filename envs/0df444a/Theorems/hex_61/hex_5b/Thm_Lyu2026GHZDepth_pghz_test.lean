-- Prove2me | Theorems.hex_61.hex_5b.Thm_Lyu2026GHZDepth_pghz_test
-- name    : Lyu2026GHZDepth.pghz_test
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:33.982136+00:00
-- url     : https://prove2.me/theorems/615bed1e-77b1-5108-995c-f8e53eface42
-- title:
--   The (P_GHZ, C) test: C (2^(m-1) - 1) <= 1 - P
-- statement:
--   With m = ceil(N/k), data 0 <= C <= P <= 1 (GHZ population P and parity amplitude C = 2|sigma(0^N,1^N)|) are reproduced by some k-producible state exactly when C (2^(m-1) - 1) <= 1 - P.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Supplemental Material Sec. S3

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem pghz_test {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {P C : ℝ} (hC0 : 0 ≤ C)
    (hCP : C ≤ P) (hP1 : P ≤ 1) :
    (∃ σ : Op N, IsKProducible k σ ∧
        (σ (zeroStr N) (zeroStr N)).re + (σ (oneStr N) (oneStr N)).re = P ∧
        2 * ‖σ (zeroStr N) (oneStr N)‖ = C) ↔
      C * (2 ^ (minBlocks N k - 1) - 1) ≤ 1 - P := by
  sorry

end Lyu2026GHZDepth
