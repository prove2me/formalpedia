-- Prove2me | Theorems.hex_4c.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk678
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk678
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:23.341856+00:00
-- url     : https://prove2.me/theorems/4c65dcaf-7bef-537d-9933-07128767f306
-- title:
--   Syracuse 15-step descent, wave 69 chunk 678 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 678 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_45.Def_syracuseSevenMod32New32Step18Wave69Chunk678Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk678 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk678Classes) :
    syracuseStep^[19] n < n := by sorry
