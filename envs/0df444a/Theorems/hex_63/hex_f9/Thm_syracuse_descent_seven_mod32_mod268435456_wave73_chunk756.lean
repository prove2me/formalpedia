-- Prove2me | Theorems.hex_63.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk756
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk756
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:40.540155+00:00
-- url     : https://prove2.me/theorems/63f950b4-d6b0-5626-ab68-e889a1eedf06
-- title:
--   Syracuse 15-step descent, wave 73 chunk 756 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 756 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_e5.Def_syracuseSevenMod32New32Step18Wave73Chunk756Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk756 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk756Classes) :
    syracuseStep^[19] n < n := by sorry
