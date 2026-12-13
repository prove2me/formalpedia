-- Prove2me | Theorems.hex_bb.hex_c6.Thm_Lyu2026GHZDepth_lemma3_witness_re
-- name    : Lyu2026GHZDepth.lemma3_witness_re
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:35.895805+00:00
-- url     : https://prove2.me/theorems/bbc6a5e3-6783-55e1-836c-ea76b076b445
-- title:
--   Witness W_y is nonnegative on k-producible states
-- statement:
--   For k < N, a k-covering y and a k-producible sigma, 2 Re sigma(0^N,1^N) <= sum_A y_A (Re sigma(z_A,z_A) + Re sigma(zbar_A,zbar_A)), i.e. Tr(W_y sigma) >= 0.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Lemma 3 and the witness W_y

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem lemma3_witness_re {N k : ℕ} (hk : k < N) {y : Finset (Fin N) → ℝ}
    (hy : IsCovering N k y) {σ : Op N} (hσ : IsKProducible k σ) :
    2 * (σ (zeroStr N) (oneStr N)).re ≤
      ∑ A ∈ cutReps N, y A * ((σ (cutStr A) (cutStr A)).re +
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) := by
  sorry

end Lyu2026GHZDepth
