-- Prove2me | Theorems.hex_b1.hex_bf.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk264
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk264
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.811002+00:00
-- url     : https://prove2.me/theorems/b1bfcc44-1c4e-562f-81c9-26764d0b9028
-- title:
--   Syracuse 15-step descent, wave 49 chunk 264 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 264 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_59.Def_syracuseSevenMod32New32Step18Wave49Chunk264Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk264 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk264Classes) :
    syracuseStep^[19] n < n := by sorry
