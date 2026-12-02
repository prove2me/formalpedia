-- Prove2me | Theorems.hex_6a.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk150
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk150
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.451188+00:00
-- url     : https://prove2.me/theorems/6a34769b-5cfa-5447-a854-5baf002282f4
-- title:
--   Syracuse 15-step descent, wave 27 chunk 150 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 150 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_ee.Def_syracuseSevenMod32New30Step14Wave27Chunk150Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk150 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk150Classes) :
    syracuseStep^[15] n < n := by sorry
