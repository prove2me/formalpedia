-- Prove2me | Theorems.hex_ce.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk46
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk46
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.596229+00:00
-- url     : https://prove2.me/theorems/ce9a8e32-f463-58ad-ad89-fc4dcb15d9a4
-- title:
--   Syracuse 15-step descent, wave 4 chunk 46 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 46 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_82.Def_syracuseSevenMod32New28Step14Wave4Chunk46Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk46 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk46Classes) :
    syracuseStep^[15] n < n := by sorry
