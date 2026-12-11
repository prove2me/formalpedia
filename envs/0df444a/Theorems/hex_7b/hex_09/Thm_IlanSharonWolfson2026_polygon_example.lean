-- Prove2me | Theorems.hex_7b.hex_09.Thm_IlanSharonWolfson2026_polygon_example
-- name    : IlanSharonWolfson2026.polygon_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:53:31.272536+00:00
-- url     : https://prove2.me/theorems/7b09f551-82ec-5377-8a7f-927581669a47
-- title:
--   The uniform rotated $(t+1)$-gon key hides $t$ copies with exactly $\log_2(t+1)$ bits
-- statement:
--   For $t\ge0$, $g\ge1$ and real $\beta$: the key with $t+1$ labels, weights $1/(t+1)$ and angles $\alpha_k=(\beta+2\pi k/(t+1))/g$ hides $t$ copies, and its entropy is $\log_2(t+1)$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.4(iii) equality case; Corollary 5.1.6(ii) with $\beta=0$

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem polygon_example (t g : ℕ) (hg : 1 ≤ g) (β : ℝ) :
    Hides (fun _ : Fin (t + 1) => 1 / ((t : ℝ) + 1))
        (fun k => (β + 2 * Real.pi * k / (t + 1)) / g) t g ∧
      entropy (fun _ : Fin (t + 1) => 1 / ((t : ℝ) + 1)) = Real.logb 2 (t + 1) := by sorry

end IlanSharonWolfson2026
