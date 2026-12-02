-- Prove2me | Theorems.hex_be.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk14
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk14
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:07.751319+00:00
-- url     : https://prove2.me/theorems/bec834cc-2bdd-520c-8634-8e42a8f1bb83
-- title:
--   Syracuse 15-step descent, wave 2 chunk 14 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 14 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_50.Def_syracuseSevenMod32New28Step14Wave2Chunk14Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk14 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk14Classes) :
    syracuseStep^[15] n < n := by sorry
