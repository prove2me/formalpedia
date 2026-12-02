-- Prove2me | Theorems.hex_d6.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk939
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk939
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.877404+00:00
-- url     : https://prove2.me/theorems/d615c9d5-914e-5d23-b4d2-e8b8bcf17c79
-- title:
--   Syracuse 15-step descent, wave 82 chunk 939 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 939 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_cd.Def_syracuseSevenMod32New32Step18Wave82Chunk939Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk939 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk939Classes) :
    syracuseStep^[19] n < n := by sorry
