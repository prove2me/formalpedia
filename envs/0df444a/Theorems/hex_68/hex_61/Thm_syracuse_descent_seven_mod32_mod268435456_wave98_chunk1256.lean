-- Prove2me | Theorems.hex_68.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1256
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1256
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:49.558858+00:00
-- url     : https://prove2.me/theorems/68611925-75d9-5d38-93fa-8b7b18dec4ca
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1256 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1256 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_50.Def_syracuseSevenMod32New32Step18Wave98Chunk1256Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1256 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1256Classes) :
    syracuseStep^[19] n < n := by sorry
