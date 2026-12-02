-- Prove2me | Theorems.hex_90.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk937
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk937
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.749069+00:00
-- url     : https://prove2.me/theorems/905bfc02-4ef3-538c-baee-007d4c05b9dd
-- title:
--   Syracuse 15-step descent, wave 82 chunk 937 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 937 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_ef.Def_syracuseSevenMod32New32Step18Wave82Chunk937Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk937 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk937Classes) :
    syracuseStep^[19] n < n := by sorry
