-- Prove2me | Theorems.hex_c5.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk108
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk108
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:37.729131+00:00
-- url     : https://prove2.me/theorems/c589811e-fd91-5242-9f43-50f5fcd96314
-- title:
--   Syracuse 15-step descent, wave 7 chunk 108 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 108 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_67.Def_syracuseSevenMod32New28Step14Wave7Chunk108Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk108 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk108Classes) :
    syracuseStep^[15] n < n := by sorry
