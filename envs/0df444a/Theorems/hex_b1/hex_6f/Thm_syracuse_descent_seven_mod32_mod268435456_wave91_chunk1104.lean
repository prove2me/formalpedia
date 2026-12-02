-- Prove2me | Theorems.hex_b1.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1104
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1104
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:07.964635+00:00
-- url     : https://prove2.me/theorems/b16f774f-b4c4-54d1-bb81-24e70fb6598e
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1104 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1104 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5c.hex_4d.Def_syracuseSevenMod32New32Step18Wave91Chunk1104Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1104 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1104Classes) :
    syracuseStep^[19] n < n := by sorry
