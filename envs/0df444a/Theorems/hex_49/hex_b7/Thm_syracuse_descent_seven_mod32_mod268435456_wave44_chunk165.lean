-- Prove2me | Theorems.hex_49.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk165
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk165
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.575684+00:00
-- url     : https://prove2.me/theorems/49b7ff31-e4e5-5fd2-a6fb-ea76dcd55509
-- title:
--   Syracuse 15-step descent, wave 44 chunk 165 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 165 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_77.Def_syracuseSevenMod32New32Step18Wave44Chunk165Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk165 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk165Classes) :
    syracuseStep^[19] n < n := by sorry
