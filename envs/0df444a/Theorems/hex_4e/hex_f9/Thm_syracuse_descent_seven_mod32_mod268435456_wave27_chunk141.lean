-- Prove2me | Theorems.hex_4e.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk141
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk141
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:35.831875+00:00
-- url     : https://prove2.me/theorems/4ef956dc-1bf9-590d-b0b1-91527aefb6e0
-- title:
--   Syracuse 15-step descent, wave 27 chunk 141 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 141 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_07.Def_syracuseSevenMod32New30Step14Wave27Chunk141Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk141 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk141Classes) :
    syracuseStep^[15] n < n := by sorry
