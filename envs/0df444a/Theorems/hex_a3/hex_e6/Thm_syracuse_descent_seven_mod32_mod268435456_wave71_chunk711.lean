-- Prove2me | Theorems.hex_a3.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk711
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk711
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.037954+00:00
-- url     : https://prove2.me/theorems/a3e625dc-8bbd-5209-a1a4-cc89e63c6582
-- title:
--   Syracuse 15-step descent, wave 71 chunk 711 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 711 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_da.hex_51.Def_syracuseSevenMod32New32Step18Wave71Chunk711Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk711 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk711Classes) :
    syracuseStep^[19] n < n := by sorry
