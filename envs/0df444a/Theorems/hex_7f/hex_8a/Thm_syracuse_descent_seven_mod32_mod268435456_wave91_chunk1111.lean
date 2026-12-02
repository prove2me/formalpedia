-- Prove2me | Theorems.hex_7f.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1111
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1111
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.460282+00:00
-- url     : https://prove2.me/theorems/7f8af7a0-46d1-5479-8bcd-892423ae253c
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1111 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1111 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8d.hex_c3.Def_syracuseSevenMod32New32Step18Wave91Chunk1111Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1111 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1111Classes) :
    syracuseStep^[19] n < n := by sorry
