-- Prove2me | Theorems.hex_76.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk932
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk932
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.324154+00:00
-- url     : https://prove2.me/theorems/76fe3573-6aba-581b-b73a-9da5c561bf72
-- title:
--   Syracuse 15-step descent, wave 82 chunk 932 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 932 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_e8.Def_syracuseSevenMod32New32Step18Wave82Chunk932Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk932 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk932Classes) :
    syracuseStep^[19] n < n := by sorry
