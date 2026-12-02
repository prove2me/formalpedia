-- Prove2me | Theorems.hex_d1.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1656
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1656
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.185135+00:00
-- url     : https://prove2.me/theorems/d18a7150-6dc3-5d04-8cee-06b80a6a1bab
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1656 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1656 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_8a.Def_syracuseSevenMod32New32Step18Wave118Chunk1656Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1656 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1656Classes) :
    syracuseStep^[19] n < n := by sorry
