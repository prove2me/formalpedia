-- Prove2me | Theorems.hex_b8.hex_82.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk101
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk101
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:36.890184+00:00
-- url     : https://prove2.me/theorems/b882786a-862b-54ea-b8aa-e079f570b3f3
-- title:
--   Syracuse 15-step descent, wave 7 chunk 101 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 101 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_45.Def_syracuseSevenMod32New28Step14Wave7Chunk101Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk101 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk101Classes) :
    syracuseStep^[15] n < n := by sorry
