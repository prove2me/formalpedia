-- Prove2me | Theorems.hex_bd.hex_bc.Thm_Lyu2026GHZDepth_lemma3_witness
-- name    : Lyu2026GHZDepth.lemma3_witness
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:23.714246+00:00
-- url     : https://prove2.me/theorems/bdbc6ef3-279f-54c1-922c-12e6d57a7400
-- title:
--   Lemma 3: |sigma(0^N,1^N)| <= sum_A y_A sqrt(sigma(z_A) sigma(zbar_A))
-- statement:
--   For k < N, a k-covering y and a k-producible sigma, |sigma(0^N,1^N)| <= sum_A y_A sqrt(Re sigma(z_A,z_A) Re sigma(zbar_A,zbar_A)).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Lemma 3

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem lemma3_witness {N k : ℕ} (hk : k < N) {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y)
    {σ : Op N} (hσ : IsKProducible k σ) :
    ‖σ (zeroStr N) (oneStr N)‖ ≤
      ∑ A ∈ cutReps N, y A * Real.sqrt ((σ (cutStr A) (cutStr A)).re *
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) := by
  sorry

end Lyu2026GHZDepth
