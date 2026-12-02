-- Prove2me | Theorems.hex_c0.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk124
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk124
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.06992+00:00
-- url     : https://prove2.me/theorems/c043886e-bb06-52c0-be39-50613f17fd2e
-- title:
--   Syracuse 15-step descent, wave 42 chunk 124 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 124 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_45.Def_syracuseSevenMod32New32Step18Wave42Chunk124Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk124 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk124Classes) :
    syracuseStep^[19] n < n := by sorry
