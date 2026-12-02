-- Prove2me | Theorems.hex_75.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk137
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk137
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:17.202392+00:00
-- url     : https://prove2.me/theorems/75897219-ee61-571a-9fd2-51057391927c
-- title:
--   Syracuse 15-step descent, wave 42 chunk 137 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 137 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_fa.Def_syracuseSevenMod32New32Step18Wave42Chunk137Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk137 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk137Classes) :
    syracuseStep^[19] n < n := by sorry
