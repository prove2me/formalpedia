-- Prove2me | Theorems.hex_af.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk567
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk567
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.309374+00:00
-- url     : https://prove2.me/theorems/afd798a0-d611-5a22-8d3b-b24405a1933c
-- title:
--   Syracuse 15-step descent, wave 64 chunk 567 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 567 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_1f.Def_syracuseSevenMod32New32Step18Wave64Chunk567Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk567 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk567Classes) :
    syracuseStep^[19] n < n := by sorry
