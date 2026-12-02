-- Prove2me | Theorems.hex_7b.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk892
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk892
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:01.042324+00:00
-- url     : https://prove2.me/theorems/7b2a6d78-8513-599f-b894-ec2c5eac4f2d
-- title:
--   Syracuse 15-step descent, wave 80 chunk 892 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 892 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_bb.Def_syracuseSevenMod32New32Step18Wave80Chunk892Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk892 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk892Classes) :
    syracuseStep^[19] n < n := by sorry
