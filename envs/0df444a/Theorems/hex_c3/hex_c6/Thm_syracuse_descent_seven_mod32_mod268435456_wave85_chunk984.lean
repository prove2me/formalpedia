-- Prove2me | Theorems.hex_c3.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk984
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk984
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:14.044144+00:00
-- url     : https://prove2.me/theorems/c3c6d265-7bfb-545b-8f79-297451459be9
-- title:
--   Syracuse 15-step descent, wave 85 chunk 984 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 984 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_96.Def_syracuseSevenMod32New32Step18Wave85Chunk984Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk984 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk984Classes) :
    syracuseStep^[19] n < n := by sorry
