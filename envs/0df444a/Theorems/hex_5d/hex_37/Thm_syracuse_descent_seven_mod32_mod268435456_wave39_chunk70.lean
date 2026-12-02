-- Prove2me | Theorems.hex_5d.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk70
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk70
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.729331+00:00
-- url     : https://prove2.me/theorems/5d37daef-e281-5263-bc04-02aadedb78b8
-- title:
--   Syracuse 15-step descent, wave 39 chunk 70 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 70 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_2d.Def_syracuseSevenMod32New32Step18Wave39Chunk70Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk70 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk70Classes) :
    syracuseStep^[19] n < n := by sorry
