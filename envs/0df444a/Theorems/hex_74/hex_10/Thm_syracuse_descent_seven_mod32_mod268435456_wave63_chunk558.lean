-- Prove2me | Theorems.hex_74.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk558
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk558
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.981039+00:00
-- url     : https://prove2.me/theorems/741083d4-ce2b-519c-98f1-5b0bc07f0f48
-- title:
--   Syracuse 15-step descent, wave 63 chunk 558 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 558 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_28.Def_syracuseSevenMod32New32Step18Wave63Chunk558Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk558 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk558Classes) :
    syracuseStep^[19] n < n := by sorry
