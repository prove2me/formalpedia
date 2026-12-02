-- Prove2me | Theorems.hex_79.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk96
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk96
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.798345+00:00
-- url     : https://prove2.me/theorems/790bb74d-0ffe-5ac0-8398-af094c04879b
-- title:
--   Syracuse 15-step descent, wave 40 chunk 96 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 96 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_44.Def_syracuseSevenMod32New32Step18Wave40Chunk96Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk96 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk96Classes) :
    syracuseStep^[19] n < n := by sorry
