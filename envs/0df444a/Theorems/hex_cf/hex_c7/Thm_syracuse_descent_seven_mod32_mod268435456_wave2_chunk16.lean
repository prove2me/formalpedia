-- Prove2me | Theorems.hex_cf.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk16
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk16
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:08.767636+00:00
-- url     : https://prove2.me/theorems/cfc7140c-ddb6-55e1-99b3-3e0984414548
-- title:
--   Syracuse 15-step descent, wave 2 chunk 16 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 16 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_8a.Def_syracuseSevenMod32New28Step14Wave2Chunk16Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk16 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk16Classes) :
    syracuseStep^[15] n < n := by sorry
