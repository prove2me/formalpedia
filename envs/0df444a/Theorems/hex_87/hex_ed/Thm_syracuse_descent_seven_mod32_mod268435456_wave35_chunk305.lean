-- Prove2me | Theorems.hex_87.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk305
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk305
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.696729+00:00
-- url     : https://prove2.me/theorems/87ed7952-e68f-5585-aaa5-fc8f71700974
-- title:
--   Syracuse 15-step descent, wave 35 chunk 305 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 305 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_aa.hex_ce.Def_syracuseSevenMod32New30Step14Wave35Chunk305Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk305 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk305Classes) :
    syracuseStep^[15] n < n := by sorry
