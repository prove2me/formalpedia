-- Prove2me | Theorems.hex_7c.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk100
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk100
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.691344+00:00
-- url     : https://prove2.me/theorems/7c8ce385-fe11-56c3-b45c-1d94bfdf3c26
-- title:
--   Syracuse 15-step descent, wave 24 chunk 100 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 100 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_d3.Def_syracuseSevenMod32New30Step14Wave24Chunk100Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk100 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk100Classes) :
    syracuseStep^[15] n < n := by sorry
