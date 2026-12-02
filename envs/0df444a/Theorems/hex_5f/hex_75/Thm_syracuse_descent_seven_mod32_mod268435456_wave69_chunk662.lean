-- Prove2me | Theorems.hex_5f.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk662
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk662
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:21.390418+00:00
-- url     : https://prove2.me/theorems/5f752e9a-befe-523e-ab99-555636c01165
-- title:
--   Syracuse 15-step descent, wave 69 chunk 662 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 662 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_20.Def_syracuseSevenMod32New32Step18Wave69Chunk662Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk662 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk662Classes) :
    syracuseStep^[19] n < n := by sorry
