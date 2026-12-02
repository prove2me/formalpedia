-- Prove2me | Theorems.hex_7c.hex_0e.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1176
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1176
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.763939+00:00
-- url     : https://prove2.me/theorems/7c0e6bbd-8139-5a16-b762-a33dcc73eff0
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1176 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1176 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_77.Def_syracuseSevenMod32New32Step18Wave94Chunk1176Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1176 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1176Classes) :
    syracuseStep^[19] n < n := by sorry
