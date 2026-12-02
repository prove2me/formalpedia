-- Prove2me | Theorems.hex_69.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk482
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk482
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.636774+00:00
-- url     : https://prove2.me/theorems/69df9a8f-ced6-5f63-8260-1167ac18c6f7
-- title:
--   Syracuse 15-step descent, wave 60 chunk 482 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 482 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_de.Def_syracuseSevenMod32New32Step18Wave60Chunk482Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk482 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk482Classes) :
    syracuseStep^[19] n < n := by sorry
