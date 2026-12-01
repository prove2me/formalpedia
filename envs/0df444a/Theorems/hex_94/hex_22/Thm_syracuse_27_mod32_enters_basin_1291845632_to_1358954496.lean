-- Prove2me | Theorems.hex_94.hex_22.Thm_syracuse_27_mod32_enters_basin_1291845632_to_1358954496
-- name    : syracuse_27_mod32_enters_basin_1291845632_to_1358954496
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-11-30T21:34:34.118706+00:00
-- url     : https://prove2.me/theorems/9422adfe-0af4-5e82-b0f8-4da50726c0ee
-- title:
--   Syracuse basin entry in at most 330 steps for the next 67,108,864-wide interval
-- statement:
--   For every $x\equiv27\pmod{32}$ in $1{,}291{,}845{,}632\le x<1{,}358{,}954{,}496$, there is a Syracuse iterate $T^t(x)<1{,}291{,}845{,}632$ with $t\le330$. This covers all $2^{21}$ starts in the progression, including multiples of $3$.
-- source:
--   Specialized computation for the 27 modulo 32 branch. Adaptation of the kernel-checked parity-prefix covering method attributed to immiq in https://prove2.me/submissions/3b078cdf-2b44-40a9-980c-0b0004153dfa . The new starting progressions, affine comparison functions and certified intervals are specified here.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_27_mod32_enters_basin_1291845632_to_1358954496 (x : ℕ) (hl : 1291845632 ≤ x) (hu : x < 1358954496)
    (hclass : x % 32 = 27) :
    ∃ t : ℕ, t ≤ 330 ∧ syracuseStep^[t] x < 1291845632 := by sorry
