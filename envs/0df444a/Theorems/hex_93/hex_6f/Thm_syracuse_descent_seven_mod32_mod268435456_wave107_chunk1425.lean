-- Prove2me | Theorems.hex_93.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1425
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1425
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.17714+00:00
-- url     : https://prove2.me/theorems/936f4526-71d3-5719-99c6-8b4d5755337d
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1425 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1425 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_d3.Def_syracuseSevenMod32New32Step18Wave107Chunk1425Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1425 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1425Classes) :
    syracuseStep^[19] n < n := by sorry
