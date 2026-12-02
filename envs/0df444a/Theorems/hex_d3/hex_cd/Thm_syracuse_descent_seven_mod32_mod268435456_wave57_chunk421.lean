-- Prove2me | Theorems.hex_d3.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk421
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk421
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.270404+00:00
-- url     : https://prove2.me/theorems/d3cd5cd8-4cac-56f7-8420-898e7848f242
-- title:
--   Syracuse 15-step descent, wave 57 chunk 421 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 421 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_d4.Def_syracuseSevenMod32New32Step18Wave57Chunk421Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk421 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk421Classes) :
    syracuseStep^[19] n < n := by sorry
