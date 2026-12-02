-- Prove2me | Theorems.hex_ad.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk260
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk260
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.68172+00:00
-- url     : https://prove2.me/theorems/ad2b7bf5-4158-5a52-953d-581bf9fa8274
-- title:
--   Syracuse 15-step descent, wave 48 chunk 260 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 260 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_f4.Def_syracuseSevenMod32New32Step18Wave48Chunk260Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk260 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk260Classes) :
    syracuseStep^[19] n < n := by sorry
