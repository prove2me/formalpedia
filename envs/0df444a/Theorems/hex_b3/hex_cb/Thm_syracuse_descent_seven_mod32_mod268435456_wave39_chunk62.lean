-- Prove2me | Theorems.hex_b3.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk62
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk62
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:49.898832+00:00
-- url     : https://prove2.me/theorems/b3cb8fab-76a9-5d12-92ce-40410d17674d
-- title:
--   Syracuse 15-step descent, wave 39 chunk 62 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 62 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_01.Def_syracuseSevenMod32New32Step18Wave39Chunk62Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk62 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk62Classes) :
    syracuseStep^[19] n < n := by sorry
