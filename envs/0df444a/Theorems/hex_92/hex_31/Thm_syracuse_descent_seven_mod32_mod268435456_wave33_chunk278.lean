-- Prove2me | Theorems.hex_92.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk278
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk278
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:53.478844+00:00
-- url     : https://prove2.me/theorems/923147fb-32fa-5871-98a8-b7f4afb9843a
-- title:
--   Syracuse 15-step descent, wave 33 chunk 278 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 278 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_de.Def_syracuseSevenMod32New30Step14Wave33Chunk278Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk278 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk278Classes) :
    syracuseStep^[15] n < n := by sorry
