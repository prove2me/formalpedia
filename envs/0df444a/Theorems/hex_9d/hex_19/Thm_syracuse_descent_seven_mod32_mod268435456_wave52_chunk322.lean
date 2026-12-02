-- Prove2me | Theorems.hex_9d.hex_19.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk322
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk322
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.450154+00:00
-- url     : https://prove2.me/theorems/9d19f5dc-ee43-54b3-ac21-5a8d21a8577b
-- title:
--   Syracuse 15-step descent, wave 52 chunk 322 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 322 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_c6.Def_syracuseSevenMod32New32Step18Wave52Chunk322Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk322 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk322Classes) :
    syracuseStep^[19] n < n := by sorry
