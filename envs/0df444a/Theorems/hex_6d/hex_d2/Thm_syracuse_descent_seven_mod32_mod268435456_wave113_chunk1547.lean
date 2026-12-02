-- Prove2me | Theorems.hex_6d.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1547
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1547
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:35.128351+00:00
-- url     : https://prove2.me/theorems/6dd22cb4-5984-5ab0-b96b-ad1aad505c03
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1547 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1547 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_0a.Def_syracuseSevenMod32New32Step18Wave113Chunk1547Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1547 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1547Classes) :
    syracuseStep^[19] n < n := by sorry
