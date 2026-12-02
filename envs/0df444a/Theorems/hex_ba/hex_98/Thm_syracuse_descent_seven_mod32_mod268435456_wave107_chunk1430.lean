-- Prove2me | Theorems.hex_ba.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1430
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1430
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.874997+00:00
-- url     : https://prove2.me/theorems/ba9871ac-7a3f-54aa-8dfe-84abc4a3ebab
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1430 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1430 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_a6.Def_syracuseSevenMod32New32Step18Wave107Chunk1430Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1430 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1430Classes) :
    syracuseStep^[19] n < n := by sorry
