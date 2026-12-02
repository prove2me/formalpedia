-- Prove2me | Theorems.hex_8a.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk961
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk961
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.154158+00:00
-- url     : https://prove2.me/theorems/8a4dd22c-4c3d-5ca5-a360-83cdaf10f6fd
-- title:
--   Syracuse 15-step descent, wave 84 chunk 961 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 961 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_e3.Def_syracuseSevenMod32New32Step18Wave84Chunk961Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk961 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk961Classes) :
    syracuseStep^[19] n < n := by sorry
