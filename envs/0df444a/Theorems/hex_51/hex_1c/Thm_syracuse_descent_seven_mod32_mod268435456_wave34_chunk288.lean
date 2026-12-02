-- Prove2me | Theorems.hex_51.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk288
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk288
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.546279+00:00
-- url     : https://prove2.me/theorems/511c8ee3-b837-59f5-a572-596d9d65401f
-- title:
--   Syracuse 15-step descent, wave 34 chunk 288 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 288 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_7e.Def_syracuseSevenMod32New30Step14Wave34Chunk288Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk288 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk288Classes) :
    syracuseStep^[15] n < n := by sorry
