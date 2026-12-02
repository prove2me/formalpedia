-- Prove2me | Theorems.hex_d7.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk46
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk46
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:54.19483+00:00
-- url     : https://prove2.me/theorems/d7dc9340-5786-57e2-8ef7-69f11a2615ce
-- title:
--   Syracuse 15-step descent, wave 22 chunk 46 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 46 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_99.Def_syracuseSevenMod32New30Step14Wave22Chunk46Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk46 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk46Classes) :
    syracuseStep^[15] n < n := by sorry
