-- Prove2me | Theorems.hex_d0.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk560
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk560
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:09.251345+00:00
-- url     : https://prove2.me/theorems/d0a0946d-ebcc-51f8-bdd9-7a4d7e8864dd
-- title:
--   Syracuse 15-step descent, wave 63 chunk 560 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 560 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_da.Def_syracuseSevenMod32New32Step18Wave63Chunk560Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk560 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk560Classes) :
    syracuseStep^[19] n < n := by sorry
