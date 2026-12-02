-- Prove2me | Theorems.hex_af.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk54
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk54
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.463456+00:00
-- url     : https://prove2.me/theorems/afed7123-d202-5414-951e-61ee48d3c817
-- title:
--   Syracuse 15-step descent, wave 22 chunk 54 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 54 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_51.Def_syracuseSevenMod32New30Step14Wave22Chunk54Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk54 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk54Classes) :
    syracuseStep^[15] n < n := by sorry
