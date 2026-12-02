-- Prove2me | Theorems.hex_b5.hex_b8.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk08
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk08
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:35.736157+00:00
-- url     : https://prove2.me/theorems/b5b86164-5c13-5c74-b58a-7492e6fa39ca
-- title:
--   Syracuse 15-step descent, wave 36 chunk 8 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 8 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_af.Def_syracuseSevenMod32New32Step18Wave36Chunk08Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk08 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk08Classes) :
    syracuseStep^[19] n < n := by sorry
