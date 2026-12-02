-- Prove2me | Theorems.hex_71.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk99
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk99
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.682182+00:00
-- url     : https://prove2.me/theorems/71c42ece-4975-5bf4-a09a-64210aa4f1a7
-- title:
--   Syracuse 15-step descent, wave 40 chunk 99 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 99 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_ae.Def_syracuseSevenMod32New32Step18Wave40Chunk99Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk99 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk99Classes) :
    syracuseStep^[19] n < n := by sorry
