-- Prove2me | Theorems.hex_c5.hex_70.Thm_IlanSharonWolfson2026_lemma303
-- name    : IlanSharonWolfson2026.lemma303
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:51:20.213005+00:00
-- url     : https://prove2.me/theorems/c570665f-78bd-595c-91b3-3f3cd4a04e8a
-- title:
--   Lemma 3.0.3 (arithmetic core): $K\mid gm\iff d_0\mid m$
-- statement:
--   For $K\ge1$, $g\ge0$ and every integer $m$: $K$ divides $gm$ if and only if $d_0=K/\gcd(K,g)$ divides $m$. (A coherence between rungs $r,s$ has charge difference $g(r-s)$, so it survives the cyclic twirl exactly when $d_0\mid r-s$.)
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Lemma 3.0.3

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem lemma303 {K : ℕ} (hK : 1 ≤ K) (g : ℕ) (m : ℤ) :
    (K : ℤ) ∣ (g : ℤ) * m ↔ (d0 K g : ℤ) ∣ m := by sorry

end IlanSharonWolfson2026
