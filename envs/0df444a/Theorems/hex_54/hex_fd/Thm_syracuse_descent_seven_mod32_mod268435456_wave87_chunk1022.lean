-- Prove2me | Theorems.hex_54.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1022
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1022
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.063332+00:00
-- url     : https://prove2.me/theorems/54fdb320-eec1-5141-b94d-b447b6faf415
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1022 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1022 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_f5.Def_syracuseSevenMod32New32Step18Wave87Chunk1022Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1022 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1022Classes) :
    syracuseStep^[19] n < n := by sorry
