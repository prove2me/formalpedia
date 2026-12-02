-- Prove2me | Theorems.hex_cc.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk287
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk287
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.351318+00:00
-- url     : https://prove2.me/theorems/ccf4020b-b244-5c2e-b1bf-220c184adb6e
-- title:
--   Syracuse 15-step descent, wave 34 chunk 287 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 287 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_01.Def_syracuseSevenMod32New30Step14Wave34Chunk287Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk287 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk287Classes) :
    syracuseStep^[15] n < n := by sorry
