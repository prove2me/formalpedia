-- Prove2me | Theorems.hex_53.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk136
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk136
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.326798+00:00
-- url     : https://prove2.me/theorems/537a733d-2fbb-56db-a947-e2c660c8cf46
-- title:
--   Syracuse 15-step descent, wave 16 chunk 136 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 136 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_fd.Def_syracuseSevenMod32New28Step16Wave16Chunk136Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk136 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk136Classes) :
    syracuseStep^[17] n < n := by sorry
