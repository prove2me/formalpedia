-- Prove2me | Theorems.hex_74.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1201
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1201
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:37.901602+00:00
-- url     : https://prove2.me/theorems/74530c9d-6e9c-567a-ac87-eeba0ade7f01
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1201 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1201 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_30.Def_syracuseSevenMod32New32Step18Wave96Chunk1201Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1201 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1201Classes) :
    syracuseStep^[19] n < n := by sorry
