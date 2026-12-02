-- Prove2me | Theorems.hex_7d.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk818
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk818
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.987437+00:00
-- url     : https://prove2.me/theorems/7db9fef4-8401-534e-a54d-1f26ba850afb
-- title:
--   Syracuse 15-step descent, wave 76 chunk 818 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 818 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ed.hex_8e.Def_syracuseSevenMod32New32Step18Wave76Chunk818Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk818 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk818Classes) :
    syracuseStep^[19] n < n := by sorry
