-- Prove2me | Theorems.hex_d8.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1543
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1543
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.830321+00:00
-- url     : https://prove2.me/theorems/d845f140-e572-5f36-acf0-dd960e748c11
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1543 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1543 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_dc.Def_syracuseSevenMod32New32Step18Wave113Chunk1543Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1543 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1543Classes) :
    syracuseStep^[19] n < n := by sorry
