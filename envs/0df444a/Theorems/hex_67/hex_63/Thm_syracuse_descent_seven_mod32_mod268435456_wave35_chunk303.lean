-- Prove2me | Theorems.hex_67.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk303
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk303
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.211026+00:00
-- url     : https://prove2.me/theorems/6763446b-bbf5-58db-8275-60d2b2f5722b
-- title:
--   Syracuse 15-step descent, wave 35 chunk 303 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 303 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_f9.Def_syracuseSevenMod32New30Step14Wave35Chunk303Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk303 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk303Classes) :
    syracuseStep^[15] n < n := by sorry
