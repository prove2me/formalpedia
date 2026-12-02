-- Prove2me | Theorems.hex_ba.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1520
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1520
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:54.670305+00:00
-- url     : https://prove2.me/theorems/badfbe1b-9a48-50fe-b69a-45d3cfd26b18
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1520 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1520 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d0.hex_c1.Def_syracuseSevenMod32New32Step18Wave111Chunk1520Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1520 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1520Classes) :
    syracuseStep^[19] n < n := by sorry
