-- Prove2me | Theorems.hex_75.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1509
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1509
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.182917+00:00
-- url     : https://prove2.me/theorems/75750cc2-9fd8-556f-a764-aa5195fb893b
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1509 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1509 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d4.hex_ac.Def_syracuseSevenMod32New32Step18Wave111Chunk1509Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1509 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1509Classes) :
    syracuseStep^[19] n < n := by sorry
