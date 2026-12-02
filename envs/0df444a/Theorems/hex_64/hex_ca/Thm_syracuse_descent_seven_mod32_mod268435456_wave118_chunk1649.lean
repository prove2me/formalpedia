-- Prove2me | Theorems.hex_64.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1649
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1649
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:05.989786+00:00
-- url     : https://prove2.me/theorems/64cadfdf-9a5f-5038-bae8-1ff1335dcca9
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1649 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1649 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_60.Def_syracuseSevenMod32New32Step18Wave118Chunk1649Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1649 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1649Classes) :
    syracuseStep^[19] n < n := by sorry
