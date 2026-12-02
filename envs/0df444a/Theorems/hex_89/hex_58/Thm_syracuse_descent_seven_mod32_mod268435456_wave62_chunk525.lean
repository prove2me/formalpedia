-- Prove2me | Theorems.hex_89.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk525
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk525
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.01404+00:00
-- url     : https://prove2.me/theorems/8958f15e-dc8f-56d1-aff3-af048ce76a47
-- title:
--   Syracuse 15-step descent, wave 62 chunk 525 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 525 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_47.Def_syracuseSevenMod32New32Step18Wave62Chunk525Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk525 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk525Classes) :
    syracuseStep^[19] n < n := by sorry
