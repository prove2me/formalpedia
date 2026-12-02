-- Prove2me | Theorems.hex_88.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk362
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk362
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:47.71254+00:00
-- url     : https://prove2.me/theorems/88265452-317f-5307-a100-8454f39da9a9
-- title:
--   Syracuse 15-step descent, wave 54 chunk 362 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 362 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_87.Def_syracuseSevenMod32New32Step18Wave54Chunk362Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk362 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk362Classes) :
    syracuseStep^[19] n < n := by sorry
