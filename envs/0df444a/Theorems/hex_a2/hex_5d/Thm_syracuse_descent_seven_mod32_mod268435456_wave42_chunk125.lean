-- Prove2me | Theorems.hex_a2.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk125
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk125
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.260541+00:00
-- url     : https://prove2.me/theorems/a25d38dd-f65e-5e39-8769-6dcb7e34ab66
-- title:
--   Syracuse 15-step descent, wave 42 chunk 125 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 125 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_f7.Def_syracuseSevenMod32New32Step18Wave42Chunk125Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk125 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk125Classes) :
    syracuseStep^[19] n < n := by sorry
