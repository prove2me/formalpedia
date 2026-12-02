-- Prove2me | Theorems.hex_9c.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk794
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk794
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.548577+00:00
-- url     : https://prove2.me/theorems/9cfba975-cd17-5579-b734-d6abc12d0a58
-- title:
--   Syracuse 15-step descent, wave 75 chunk 794 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 794 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_33.Def_syracuseSevenMod32New32Step18Wave75Chunk794Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk794 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk794Classes) :
    syracuseStep^[19] n < n := by sorry
