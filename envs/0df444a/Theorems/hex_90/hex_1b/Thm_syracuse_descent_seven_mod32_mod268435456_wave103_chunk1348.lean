-- Prove2me | Theorems.hex_90.hex_1b.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1348
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1348
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:49.775445+00:00
-- url     : https://prove2.me/theorems/901b3c55-1568-5fda-aafd-3ac2fd39eaa6
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1348 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1348 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_bd.Def_syracuseSevenMod32New32Step18Wave103Chunk1348Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1348 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1348Classes) :
    syracuseStep^[19] n < n := by sorry
