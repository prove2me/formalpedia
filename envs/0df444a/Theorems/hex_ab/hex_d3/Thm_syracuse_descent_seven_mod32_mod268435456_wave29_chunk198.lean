-- Prove2me | Theorems.hex_ab.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk198
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk198
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.71828+00:00
-- url     : https://prove2.me/theorems/abd354ae-cc87-531e-9315-20e9c1233cae
-- title:
--   Syracuse 15-step descent, wave 29 chunk 198 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 198 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_ca.Def_syracuseSevenMod32New30Step14Wave29Chunk198Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk198 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk198Classes) :
    syracuseStep^[15] n < n := by sorry
