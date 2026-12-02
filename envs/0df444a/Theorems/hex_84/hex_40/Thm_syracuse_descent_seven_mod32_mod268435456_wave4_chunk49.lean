-- Prove2me | Theorems.hex_84.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk49
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk49
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:16.106943+00:00
-- url     : https://prove2.me/theorems/84403325-ad44-5a9d-89a8-05ead3adeabe
-- title:
--   Syracuse 15-step descent, wave 4 chunk 49 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 49 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_78.Def_syracuseSevenMod32New28Step14Wave4Chunk49Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk49 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk49Classes) :
    syracuseStep^[15] n < n := by sorry
