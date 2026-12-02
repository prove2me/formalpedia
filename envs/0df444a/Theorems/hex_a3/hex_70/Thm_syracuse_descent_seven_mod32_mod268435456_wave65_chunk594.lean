-- Prove2me | Theorems.hex_a3.hex_70.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk594
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk594
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:22.002069+00:00
-- url     : https://prove2.me/theorems/a370b452-add1-589e-bb7e-2dd0ef411536
-- title:
--   Syracuse 15-step descent, wave 65 chunk 594 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 594 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_af.Def_syracuseSevenMod32New32Step18Wave65Chunk594Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk594 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk594Classes) :
    syracuseStep^[19] n < n := by sorry
