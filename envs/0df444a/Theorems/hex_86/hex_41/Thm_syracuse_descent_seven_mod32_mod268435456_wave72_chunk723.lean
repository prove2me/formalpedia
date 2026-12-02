-- Prove2me | Theorems.hex_86.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk723
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk723
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:05.867056+00:00
-- url     : https://prove2.me/theorems/86412d17-5b9a-5909-83de-7970f7f9f67e
-- title:
--   Syracuse 15-step descent, wave 72 chunk 723 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 723 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a6.hex_5b.Def_syracuseSevenMod32New32Step18Wave72Chunk723Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk723 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk723Classes) :
    syracuseStep^[19] n < n := by sorry
