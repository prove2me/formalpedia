-- Prove2me | Theorems.hex_a7.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk323
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk323
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.522909+00:00
-- url     : https://prove2.me/theorems/a7bbbe97-9a44-5673-92f0-a46227493664
-- title:
--   Syracuse 15-step descent, wave 52 chunk 323 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 323 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_5a.Def_syracuseSevenMod32New32Step18Wave52Chunk323Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk323 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk323Classes) :
    syracuseStep^[19] n < n := by sorry
