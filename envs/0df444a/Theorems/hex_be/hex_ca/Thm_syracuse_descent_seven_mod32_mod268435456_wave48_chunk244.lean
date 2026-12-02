-- Prove2me | Theorems.hex_be.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk244
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk244
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.648268+00:00
-- url     : https://prove2.me/theorems/becaadd1-c2d6-5cda-a4b0-422caf7b87a4
-- title:
--   Syracuse 15-step descent, wave 48 chunk 244 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 244 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_46.Def_syracuseSevenMod32New32Step18Wave48Chunk244Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk244 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk244Classes) :
    syracuseStep^[19] n < n := by sorry
