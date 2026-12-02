-- Prove2me | Theorems.hex_d9.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk438
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk438
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.94639+00:00
-- url     : https://prove2.me/theorems/d9debd57-33ee-536d-8e96-5ee04cfd177c
-- title:
--   Syracuse 15-step descent, wave 57 chunk 438 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 438 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ec.hex_2f.Def_syracuseSevenMod32New32Step18Wave57Chunk438Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk438 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk438Classes) :
    syracuseStep^[19] n < n := by sorry
