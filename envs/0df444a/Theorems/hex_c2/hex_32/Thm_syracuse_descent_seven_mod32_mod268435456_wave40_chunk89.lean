-- Prove2me | Theorems.hex_c2.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk89
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk89
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:44.769878+00:00
-- url     : https://prove2.me/theorems/c232125e-1096-5243-ae99-645a65f93d2b
-- title:
--   Syracuse 15-step descent, wave 40 chunk 89 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 89 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_84.hex_53.Def_syracuseSevenMod32New32Step18Wave40Chunk89Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk89 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk89Classes) :
    syracuseStep^[19] n < n := by sorry
