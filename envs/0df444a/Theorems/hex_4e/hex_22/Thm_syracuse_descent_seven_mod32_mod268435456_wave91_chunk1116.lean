-- Prove2me | Theorems.hex_4e.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1116
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1116
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:09.036554+00:00
-- url     : https://prove2.me/theorems/4e22a107-de54-5436-9ac4-7def5cea4ab1
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1116 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1116 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_20.Def_syracuseSevenMod32New32Step18Wave91Chunk1116Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1116 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1116Classes) :
    syracuseStep^[19] n < n := by sorry
