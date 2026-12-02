-- Prove2me | Theorems.hex_59.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1683
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1683
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:33.531018+00:00
-- url     : https://prove2.me/theorems/5989b4a8-0356-53f9-9bd8-167c3e0f73e7
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1683 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1683 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_12.Def_syracuseSevenMod32New32Step18Wave120Chunk1683Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1683 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1683Classes) :
    syracuseStep^[19] n < n := by sorry
