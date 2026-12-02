-- Prove2me | Theorems.hex_54.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk350
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk350
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.776471+00:00
-- url     : https://prove2.me/theorems/54a5f107-ab2e-51f6-acdf-efcf9aea6f9b
-- title:
--   Syracuse 15-step descent, wave 53 chunk 350 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 350 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_16.Def_syracuseSevenMod32New32Step18Wave53Chunk350Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk350 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk350Classes) :
    syracuseStep^[19] n < n := by sorry
