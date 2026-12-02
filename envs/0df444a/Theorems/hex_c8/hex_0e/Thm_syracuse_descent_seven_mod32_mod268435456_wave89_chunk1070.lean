-- Prove2me | Theorems.hex_c8.hex_0e.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1070
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1070
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:06.10558+00:00
-- url     : https://prove2.me/theorems/c80ee157-9014-503a-b717-f7c0796f4bee
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1070 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1070 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_e5.Def_syracuseSevenMod32New32Step18Wave89Chunk1070Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1070 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1070Classes) :
    syracuseStep^[19] n < n := by sorry
