-- Prove2me | Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico
-- name    : Erdos1056.prodTree_Ico
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:11:23.398299+00:00
-- url     : https://prove2.me/theorems/b774dee0-2dd4-56f2-8313-8895934ecd84
-- title:
--   prodTree computes products of intervals mod p
-- statement:
--   For all $p, d$ and $a \le b$ with $b - a \le 64 \cdot 2^d$,
--   $$\Big(\prod_{a \le x < b} x\Big) \bmod p = \mathrm{prodTree}(p, d, a, b - a).$$
--
--   _Role:_ `prodTree` (in the definition bundle) halves the range until blocks of 64 factors remain and multiplies each block out at once, so the kernel can evaluate products of a million numbers in seconds. This lemma lets every chunk below be checked by `decide +kernel`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.prodTree_Ico (p d : ℕ) {a b : ℕ} (hab : a ≤ b) (hd : b - a ≤ 64 * 2 ^ d) :
    (∏ x ∈ Ico a b, x) % p = Erdos1056.prodTree p d a (b - a) := by sorry
