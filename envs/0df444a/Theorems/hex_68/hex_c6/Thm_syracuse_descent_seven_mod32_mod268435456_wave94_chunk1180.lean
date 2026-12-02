-- Prove2me | Theorems.hex_68.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1180
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1180
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.94593+00:00
-- url     : https://prove2.me/theorems/68c6857b-3283-5e8b-b7c6-8b3ab802293b
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1180 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1180 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a9.hex_23.Def_syracuseSevenMod32New32Step18Wave94Chunk1180Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1180 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1180Classes) :
    syracuseStep^[19] n < n := by sorry
