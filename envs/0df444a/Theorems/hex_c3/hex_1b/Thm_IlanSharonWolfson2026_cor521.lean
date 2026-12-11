-- Prove2me | Theorems.hex_c3.hex_1b.Thm_IlanSharonWolfson2026_cor521
-- name    : IlanSharonWolfson2026.cor521
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:54:34.072985+00:00
-- url     : https://prove2.me/theorems/c31b2c35-9991-5d69-80b8-e646dbb6265b
-- title:
--   Corollary 5.2.1: for $g=2$, $d_0=K$ if $K$ is odd and $d_0=K/2$ if $K$ is even
-- statement:
--   For every natural number $K$, $d_0(K,2)=K/\gcd(K,2)$ equals $K$ when $K$ is odd and $K/2$ when $K$ is even.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Corollary 5.2.1 (threshold part)

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem cor521 (K : ℕ) : d0 K 2 = if K % 2 = 1 then K else K / 2 := by sorry

end IlanSharonWolfson2026
