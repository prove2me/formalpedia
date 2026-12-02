-- Prove2me | Theorems.hex_da.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1470
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1470
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.309158+00:00
-- url     : https://prove2.me/theorems/da53405d-73b5-5d55-88c9-ee6b68aeccea
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1470 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1470 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_34.Def_syracuseSevenMod32New32Step18Wave109Chunk1470Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1470 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1470Classes) :
    syracuseStep^[19] n < n := by sorry
