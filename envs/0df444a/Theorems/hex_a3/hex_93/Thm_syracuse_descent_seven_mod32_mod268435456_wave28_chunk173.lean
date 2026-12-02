-- Prove2me | Theorems.hex_a3.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk173
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk173
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.446258+00:00
-- url     : https://prove2.me/theorems/a39355a5-69c1-5765-a209-0b847dabfee0
-- title:
--   Syracuse 15-step descent, wave 28 chunk 173 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 173 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_21.Def_syracuseSevenMod32New30Step14Wave28Chunk173Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk173 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk173Classes) :
    syracuseStep^[15] n < n := by sorry
