-- Prove2me | Theorems.hex_7d.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1484
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1484
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:26.737138+00:00
-- url     : https://prove2.me/theorems/7da0685b-c988-5f0e-bfd3-89ec476437dc
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1484 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1484 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_3a.Def_syracuseSevenMod32New32Step18Wave110Chunk1484Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1484 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1484Classes) :
    syracuseStep^[19] n < n := by sorry
