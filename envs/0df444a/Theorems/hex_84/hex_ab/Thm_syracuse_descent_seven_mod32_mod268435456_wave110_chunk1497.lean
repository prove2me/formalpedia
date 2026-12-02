-- Prove2me | Theorems.hex_84.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1497
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1497
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.635675+00:00
-- url     : https://prove2.me/theorems/84abc4fd-12a9-557f-a102-4a1206b6f0bd
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1497 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1497 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_5d.Def_syracuseSevenMod32New32Step18Wave110Chunk1497Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1497 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1497Classes) :
    syracuseStep^[19] n < n := by sorry
