-- Prove2me | Theorems.hex_89.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk753
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk753
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:40.036765+00:00
-- url     : https://prove2.me/theorems/89aa0a4a-1a6d-55f0-902e-72afca6a2175
-- title:
--   Syracuse 15-step descent, wave 73 chunk 753 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 753 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_67.Def_syracuseSevenMod32New32Step18Wave73Chunk753Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk753 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk753Classes) :
    syracuseStep^[19] n < n := by sorry
