-- Prove2me | Theorems.hex_ad.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk216
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk216
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.391711+00:00
-- url     : https://prove2.me/theorems/ad1cb3c3-da27-5114-880f-1b0eaf4c32ec
-- title:
--   Syracuse 15-step descent, wave 46 chunk 216 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 216 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_e9.Def_syracuseSevenMod32New32Step18Wave46Chunk216Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk216 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk216Classes) :
    syracuseStep^[19] n < n := by sorry
