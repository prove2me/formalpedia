-- Prove2me | Theorems.hex_bf.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk827
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk827
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.995231+00:00
-- url     : https://prove2.me/theorems/bf3fa352-fa82-5bd0-9740-f2c3bccf9aae
-- title:
--   Syracuse 15-step descent, wave 77 chunk 827 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 827 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_b7.Def_syracuseSevenMod32New32Step18Wave77Chunk827Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk827 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk827Classes) :
    syracuseStep^[19] n < n := by sorry
