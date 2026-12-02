-- Prove2me | Theorems.hex_a1.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk310
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk310
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.180696+00:00
-- url     : https://prove2.me/theorems/a16f48cf-65c0-53e5-8ad1-da8d80175949
-- title:
--   Syracuse 15-step descent, wave 35 chunk 310 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 310 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d4.hex_89.Def_syracuseSevenMod32New30Step14Wave35Chunk310Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk310 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk310Classes) :
    syracuseStep^[15] n < n := by sorry
