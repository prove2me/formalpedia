-- Prove2me | Theorems.hex_88.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk03
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk03
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.331874+00:00
-- url     : https://prove2.me/theorems/88b5c34e-642f-56e5-b43a-2b328e85d3a5
-- title:
--   Syracuse 15-step descent, wave 20 chunk 3 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 3 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_de.Def_syracuseSevenMod32New30Step14Wave20Chunk03Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk03 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk03Classes) :
    syracuseStep^[15] n < n := by sorry
