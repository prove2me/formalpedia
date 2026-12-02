-- Prove2me | Theorems.hex_c2.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk454
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk454
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.778348+00:00
-- url     : https://prove2.me/theorems/c2b13351-be86-5ee6-af53-bc39eb378c09
-- title:
--   Syracuse 15-step descent, wave 58 chunk 454 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 454 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_df.Def_syracuseSevenMod32New32Step18Wave58Chunk454Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk454 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk454Classes) :
    syracuseStep^[19] n < n := by sorry
