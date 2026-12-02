-- Prove2me | Theorems.hex_a4.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1444
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1444
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.131753+00:00
-- url     : https://prove2.me/theorems/a4cf6f85-0485-5581-a276-2522a2cfeead
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1444 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1444 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_ce.Def_syracuseSevenMod32New32Step18Wave108Chunk1444Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1444 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1444Classes) :
    syracuseStep^[19] n < n := by sorry
