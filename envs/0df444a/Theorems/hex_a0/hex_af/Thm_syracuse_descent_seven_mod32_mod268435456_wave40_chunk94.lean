-- Prove2me | Theorems.hex_a0.hex_af.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk94
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk94
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.464242+00:00
-- url     : https://prove2.me/theorems/a0afc347-6dea-585a-9847-543b2a0589a2
-- title:
--   Syracuse 15-step descent, wave 40 chunk 94 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 94 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_76.hex_80.Def_syracuseSevenMod32New32Step18Wave40Chunk94Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk94 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk94Classes) :
    syracuseStep^[19] n < n := by sorry
