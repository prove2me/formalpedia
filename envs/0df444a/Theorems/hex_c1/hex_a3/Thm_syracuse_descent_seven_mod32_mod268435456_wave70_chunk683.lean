-- Prove2me | Theorems.hex_c1.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk683
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk683
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.177334+00:00
-- url     : https://prove2.me/theorems/c1a34be0-7d46-5cb7-b6ba-a562629b24d1
-- title:
--   Syracuse 15-step descent, wave 70 chunk 683 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 683 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_aa.hex_8e.Def_syracuseSevenMod32New32Step18Wave70Chunk683Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk683 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk683Classes) :
    syracuseStep^[19] n < n := by sorry
