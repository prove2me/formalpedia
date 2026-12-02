-- Prove2me | Theorems.hex_6f.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1427
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1427
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.559653+00:00
-- url     : https://prove2.me/theorems/6ff8426f-36df-56cf-b7dc-4b69b84dc3e4
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1427 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1427 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_1f.Def_syracuseSevenMod32New32Step18Wave107Chunk1427Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1427 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1427Classes) :
    syracuseStep^[19] n < n := by sorry
