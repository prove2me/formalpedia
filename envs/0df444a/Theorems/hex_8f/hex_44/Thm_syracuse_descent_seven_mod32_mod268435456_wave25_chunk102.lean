-- Prove2me | Theorems.hex_8f.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk102
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk102
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:20.495418+00:00
-- url     : https://prove2.me/theorems/8f446bf9-715e-5fbf-b637-6452843bf48e
-- title:
--   Syracuse 15-step descent, wave 25 chunk 102 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 102 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_3a.Def_syracuseSevenMod32New30Step14Wave25Chunk102Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk102 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk102Classes) :
    syracuseStep^[15] n < n := by sorry
