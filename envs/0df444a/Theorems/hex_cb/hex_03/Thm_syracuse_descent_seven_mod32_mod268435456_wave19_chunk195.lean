-- Prove2me | Theorems.hex_cb.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk195
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk195
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.216627+00:00
-- url     : https://prove2.me/theorems/cb033abf-305e-59e8-9c52-6c3a2b34b09b
-- title:
--   Syracuse 15-step descent, wave 19 chunk 195 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 195 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_ad.Def_syracuseSevenMod32New28Step16Wave19Chunk195Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk195 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk195Classes) :
    syracuseStep^[17] n < n := by sorry
