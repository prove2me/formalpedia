-- Prove2me | Theorems.hex_be.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk85
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk85
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:44.493925+00:00
-- url     : https://prove2.me/theorems/beb0a664-69eb-56d2-a762-a1f659119315
-- title:
--   Syracuse 15-step descent, wave 40 chunk 85 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 85 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_3c.Def_syracuseSevenMod32New32Step18Wave40Chunk85Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk85 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk85Classes) :
    syracuseStep^[19] n < n := by sorry
