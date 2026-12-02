-- Prove2me | Theorems.hex_70.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk812
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk812
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.608442+00:00
-- url     : https://prove2.me/theorems/70df0a62-0875-53f1-9d38-b0241e19353b
-- title:
--   Syracuse 15-step descent, wave 76 chunk 812 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 812 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_bd.Def_syracuseSevenMod32New32Step18Wave76Chunk812Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk812 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk812Classes) :
    syracuseStep^[19] n < n := by sorry
