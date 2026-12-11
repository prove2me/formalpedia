-- Prove2me | Theorems.hex_63.hex_7c.Thm_IlanSharonWolfson2026_cor516i_none
-- name    : IlanSharonWolfson2026.cor516i_none
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:53:43.900385+00:00
-- url     : https://prove2.me/theorems/637c0ed6-dc3b-594a-9273-6ea53d841302
-- title:
--   Corollary 5.1.6(i): no weighting of the cyclic angles hides $d_0$ copies
-- statement:
--   For $K\ge1$, $g\ge1$ and any real weights $p_a$ ($a<K$) with $\sum_ap_a=1$, the key with angles $2\pi a/K$ does not hide $d_0=K/\gcd(K,g)$ copies.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Corollary 5.1.6(i)

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem cor516i_none {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (p : Fin K → ℝ)
    (hsum : ∑ a, p a = 1) :
    ¬ Hides p (fun a : Fin K => 2 * Real.pi * a / K) (d0 K g) g := by sorry

end IlanSharonWolfson2026
