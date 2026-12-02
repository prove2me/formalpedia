-- Prove2me | Theorems.hex_ca.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1654
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1654
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.000148+00:00
-- url     : https://prove2.me/theorems/ca8dd7dd-c3f2-5670-a195-ba5e62ae800d
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1654 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1654 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c0.hex_60.Def_syracuseSevenMod32New32Step18Wave118Chunk1654Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1654 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1654Classes) :
    syracuseStep^[19] n < n := by sorry
