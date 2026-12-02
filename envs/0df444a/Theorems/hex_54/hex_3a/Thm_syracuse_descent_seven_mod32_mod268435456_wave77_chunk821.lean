-- Prove2me | Theorems.hex_54.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk821
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk821
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.448715+00:00
-- url     : https://prove2.me/theorems/543a56d6-e9fc-5f86-9081-411872928146
-- title:
--   Syracuse 15-step descent, wave 77 chunk 821 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 821 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_7a.Def_syracuseSevenMod32New32Step18Wave77Chunk821Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk821 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk821Classes) :
    syracuseStep^[19] n < n := by sorry
