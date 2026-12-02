-- Prove2me | Theorems.hex_8f.hex_77.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk237
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk237
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:38.615147+00:00
-- url     : https://prove2.me/theorems/8f775ec2-ac6f-56e8-9193-790ef78360df
-- title:
--   Syracuse 15-step descent, wave 47 chunk 237 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 237 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_d3.Def_syracuseSevenMod32New32Step18Wave47Chunk237Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk237 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk237Classes) :
    syracuseStep^[19] n < n := by sorry
