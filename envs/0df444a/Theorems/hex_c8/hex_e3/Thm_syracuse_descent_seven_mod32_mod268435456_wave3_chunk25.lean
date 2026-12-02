-- Prove2me | Theorems.hex_c8.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk25
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk25
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.79817+00:00
-- url     : https://prove2.me/theorems/c8e32304-9944-57c3-8894-0e3247ebcee7
-- title:
--   Syracuse 15-step descent, wave 3 chunk 25 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 25 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_1e.Def_syracuseSevenMod32New28Step14Wave3Chunk25Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk25 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk25Classes) :
    syracuseStep^[15] n < n := by sorry
