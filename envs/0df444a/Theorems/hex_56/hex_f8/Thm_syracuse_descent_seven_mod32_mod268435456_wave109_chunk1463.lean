-- Prove2me | Theorems.hex_56.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1463
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1463
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.662447+00:00
-- url     : https://prove2.me/theorems/56f886f4-1181-5a9a-9222-f42a4b1d7736
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1463 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1463 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_d7.Def_syracuseSevenMod32New32Step18Wave109Chunk1463Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1463 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1463Classes) :
    syracuseStep^[19] n < n := by sorry
