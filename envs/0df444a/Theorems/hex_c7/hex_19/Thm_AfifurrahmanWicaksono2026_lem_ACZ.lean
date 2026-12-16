-- Prove2me | Theorems.hex_c7.hex_19.Thm_AfifurrahmanWicaksono2026_lem_ACZ
-- name    : AfifurrahmanWicaksono2026.lem_ACZ
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:20.650114+00:00
-- url     : https://prove2.me/theorems/c719f32b-6107-528e-ada5-d98ea8e87c30
-- title:
--   Lemma 2.6: singular 2 x 2 integer matrices (from the literature)
-- statement:
--   For every e > 0, P_2(H; 0) = (96/pi^2) H^2 log H + C H^2 + O(H^{547/416 + e}), with C = (48/pi^2)(4 gamma - 12 zeta'(2)/pi^2 - 1). The paper quotes this from Ayyad, Cochrane and Zheng and related work.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Lemma 2.6

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem lem_ACZ (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |(P2 H 0 : ℝ) - (96 / Real.pi ^ 2 * (H : ℝ) ^ 2 * Real.log H + Cacz * (H : ℝ) ^ 2)|
          ≤ C₀ * (H : ℝ) ^ ((547 : ℝ) / 416 + ε) := by
  sorry

end AfifurrahmanWicaksono2026
