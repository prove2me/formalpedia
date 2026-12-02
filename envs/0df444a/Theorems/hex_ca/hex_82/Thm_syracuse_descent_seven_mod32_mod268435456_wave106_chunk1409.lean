-- Prove2me | Theorems.hex_ca.hex_82.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1409
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1409
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:55.437939+00:00
-- url     : https://prove2.me/theorems/ca8288dc-6fbf-5a40-8a72-14037e2d2b58
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1409 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1409 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_0c.Def_syracuseSevenMod32New32Step18Wave106Chunk1409Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1409 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1409Classes) :
    syracuseStep^[19] n < n := by sorry
