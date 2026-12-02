-- Prove2me | Theorems.hex_4c.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk89
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk89
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.38383+00:00
-- url     : https://prove2.me/theorems/4cd9cd3e-2092-5ebf-923a-c8a5fbf1b9a5
-- title:
--   Syracuse 15-step descent, wave 24 chunk 89 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 89 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a9.hex_bf.Def_syracuseSevenMod32New30Step14Wave24Chunk89Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk89 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk89Classes) :
    syracuseStep^[15] n < n := by sorry
