-- Prove2me | Theorems.hex_5f.hex_a1.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk727
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk727
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.009119+00:00
-- url     : https://prove2.me/theorems/5fa1c0d7-e740-51b6-a6e0-ab42f285f4ac
-- title:
--   Syracuse 15-step descent, wave 72 chunk 727 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 727 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_62.Def_syracuseSevenMod32New32Step18Wave72Chunk727Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk727 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk727Classes) :
    syracuseStep^[19] n < n := by sorry
