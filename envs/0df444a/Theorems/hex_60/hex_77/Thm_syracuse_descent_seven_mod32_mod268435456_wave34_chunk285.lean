-- Prove2me | Theorems.hex_60.hex_77.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk285
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk285
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.161802+00:00
-- url     : https://prove2.me/theorems/6077b956-913f-5fb4-815b-f5cff09b7fe5
-- title:
--   Syracuse 15-step descent, wave 34 chunk 285 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 285 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_22.Def_syracuseSevenMod32New30Step14Wave34Chunk285Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk285 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk285Classes) :
    syracuseStep^[15] n < n := by sorry
