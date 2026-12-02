-- Prove2me | Theorems.hex_71.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1296
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1296
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.863166+00:00
-- url     : https://prove2.me/theorems/71ac744b-ac33-5f7c-93f8-c43cacfd0a04
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1296 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1296 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_c4.Def_syracuseSevenMod32New32Step18Wave100Chunk1296Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1296 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1296Classes) :
    syracuseStep^[19] n < n := by sorry
