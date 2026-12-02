-- Prove2me | Theorems.hex_cd.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk250
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk250
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.099516+00:00
-- url     : https://prove2.me/theorems/cd691948-1513-5770-90cd-cd1a7de454fa
-- title:
--   Syracuse 15-step descent, wave 48 chunk 250 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 250 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_8b.Def_syracuseSevenMod32New32Step18Wave48Chunk250Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk250 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk250Classes) :
    syracuseStep^[19] n < n := by sorry
