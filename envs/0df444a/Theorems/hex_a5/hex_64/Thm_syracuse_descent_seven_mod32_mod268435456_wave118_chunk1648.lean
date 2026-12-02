-- Prove2me | Theorems.hex_a5.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1648
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1648
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:05.787386+00:00
-- url     : https://prove2.me/theorems/a564ba9d-6f47-5ccf-9f6c-a1aa22176bbe
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1648 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1648 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_e2.Def_syracuseSevenMod32New32Step18Wave118Chunk1648Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1648 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1648Classes) :
    syracuseStep^[19] n < n := by sorry
