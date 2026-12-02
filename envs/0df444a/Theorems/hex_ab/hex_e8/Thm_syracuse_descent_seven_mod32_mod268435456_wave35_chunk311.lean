-- Prove2me | Theorems.hex_ab.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk311
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk311
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.63138+00:00
-- url     : https://prove2.me/theorems/abe80fc3-4a34-52e7-aaca-0b79f5fd9a1a
-- title:
--   Syracuse 15-step descent, wave 35 chunk 311 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 311 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_38.Def_syracuseSevenMod32New30Step14Wave35Chunk311Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk311 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk311Classes) :
    syracuseStep^[15] n < n := by sorry
