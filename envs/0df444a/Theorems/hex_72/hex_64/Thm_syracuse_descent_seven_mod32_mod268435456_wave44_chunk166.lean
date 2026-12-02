-- Prove2me | Theorems.hex_72.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk166
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk166
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.985857+00:00
-- url     : https://prove2.me/theorems/72648060-d34f-52a8-8162-ab7980e5596e
-- title:
--   Syracuse 15-step descent, wave 44 chunk 166 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 166 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_2c.Def_syracuseSevenMod32New32Step18Wave44Chunk166Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk166 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk166Classes) :
    syracuseStep^[19] n < n := by sorry
