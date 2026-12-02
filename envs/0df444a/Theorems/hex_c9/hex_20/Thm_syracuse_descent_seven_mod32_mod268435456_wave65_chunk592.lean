-- Prove2me | Theorems.hex_c9.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk592
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk592
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:21.48968+00:00
-- url     : https://prove2.me/theorems/c920237b-86b0-55d9-91de-b7f765524111
-- title:
--   Syracuse 15-step descent, wave 65 chunk 592 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 592 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_b8.Def_syracuseSevenMod32New32Step18Wave65Chunk592Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk592 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk592Classes) :
    syracuseStep^[19] n < n := by sorry
