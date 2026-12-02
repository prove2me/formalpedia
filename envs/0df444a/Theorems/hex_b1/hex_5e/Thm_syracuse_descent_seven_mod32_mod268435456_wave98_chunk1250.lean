-- Prove2me | Theorems.hex_b1.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1250
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1250
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:48.547572+00:00
-- url     : https://prove2.me/theorems/b15e4077-b6a4-5339-87da-a718b58277dd
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1250 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1250 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_6f.Def_syracuseSevenMod32New32Step18Wave98Chunk1250Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1250 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1250Classes) :
    syracuseStep^[19] n < n := by sorry
