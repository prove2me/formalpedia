-- Prove2me | Theorems.hex_75.hex_52.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk431
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk431
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.762564+00:00
-- url     : https://prove2.me/theorems/7552fcbf-42f9-5fa5-88b3-55242a41b17d
-- title:
--   Syracuse 15-step descent, wave 57 chunk 431 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 431 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_a7.Def_syracuseSevenMod32New32Step18Wave57Chunk431Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk431 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk431Classes) :
    syracuseStep^[19] n < n := by sorry
