-- Prove2me | Theorems.hex_80.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk18
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk18
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:09.347753+00:00
-- url     : https://prove2.me/theorems/8075af5b-1aa6-5b65-9bd5-34304498a7de
-- title:
--   Syracuse 15-step descent, wave 2 chunk 18 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 18 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_df.hex_d4.Def_syracuseSevenMod32New28Step14Wave2Chunk18Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk18 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk18Classes) :
    syracuseStep^[15] n < n := by sorry
