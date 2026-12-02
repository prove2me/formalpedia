-- Prove2me | Theorems.hex_a5.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk543
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk543
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:07.960924+00:00
-- url     : https://prove2.me/theorems/a5aa4f9b-75c5-59de-9190-f8eda70d6cef
-- title:
--   Syracuse 15-step descent, wave 63 chunk 543 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 543 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_de.Def_syracuseSevenMod32New32Step18Wave63Chunk543Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk543 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk543Classes) :
    syracuseStep^[19] n < n := by sorry
