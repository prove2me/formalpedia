-- Prove2me | Theorems.hex_92.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk925
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk925
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.837516+00:00
-- url     : https://prove2.me/theorems/92b6c3d7-e5d8-5597-9196-ec2f1736e82d
-- title:
--   Syracuse 15-step descent, wave 82 chunk 925 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 925 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_06.Def_syracuseSevenMod32New32Step18Wave82Chunk925Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk925 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk925Classes) :
    syracuseStep^[19] n < n := by sorry
