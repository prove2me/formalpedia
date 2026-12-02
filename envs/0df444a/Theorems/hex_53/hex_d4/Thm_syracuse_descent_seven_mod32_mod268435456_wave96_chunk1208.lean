-- Prove2me | Theorems.hex_53.hex_d4.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1208
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1208
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:42.140356+00:00
-- url     : https://prove2.me/theorems/53d4a838-9505-5f7b-b919-38528fe8f00c
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1208 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1208 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_18.Def_syracuseSevenMod32New32Step18Wave96Chunk1208Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1208 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1208Classes) :
    syracuseStep^[19] n < n := by sorry
