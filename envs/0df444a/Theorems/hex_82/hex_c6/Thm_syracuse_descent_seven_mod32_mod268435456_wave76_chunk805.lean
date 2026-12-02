-- Prove2me | Theorems.hex_82.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk805
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk805
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:06.780077+00:00
-- url     : https://prove2.me/theorems/82c69570-e88f-53ea-aea6-75f587562dcd
-- title:
--   Syracuse 15-step descent, wave 76 chunk 805 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 805 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_71.Def_syracuseSevenMod32New32Step18Wave76Chunk805Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk805 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk805Classes) :
    syracuseStep^[19] n < n := by sorry
