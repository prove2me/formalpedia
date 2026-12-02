-- Prove2me | Theorems.hex_b6.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_step15_chunk02
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_chunk02
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:12:19.759352+00:00
-- url     : https://prove2.me/theorems/b63401f3-dfd0-52c5-acc8-89039a28f172
-- title:
--   Syracuse 15-step descent on chunk 2 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in chunk 2 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_e6.Def_syracuseSevenMod32New28Step14Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_chunk02 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Chunk02Classes) :
    syracuseStep^[15] n < n := by sorry
