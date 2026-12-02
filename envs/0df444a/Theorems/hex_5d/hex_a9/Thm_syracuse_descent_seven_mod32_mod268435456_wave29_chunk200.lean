-- Prove2me | Theorems.hex_5d.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk200
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk200
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:17:01.128818+00:00
-- url     : https://prove2.me/theorems/5da95562-3326-5cad-b44c-6c63541e7bf9
-- title:
--   Syracuse 15-step descent, wave 29 chunk 200 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 200 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_10.Def_syracuseSevenMod32New30Step14Wave29Chunk200Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk200 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk200Classes) :
    syracuseStep^[15] n < n := by sorry
