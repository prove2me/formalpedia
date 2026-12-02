-- Prove2me | Theorems.hex_87.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk19
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk19
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:08.523398+00:00
-- url     : https://prove2.me/theorems/87b91d53-cb07-5bd4-89be-2bb30694b815
-- title:
--   Syracuse 15-step descent, wave 2 chunk 19 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 19 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_41.Def_syracuseSevenMod32New28Step14Wave2Chunk19Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk19 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk19Classes) :
    syracuseStep^[15] n < n := by sorry
