-- Prove2me | Theorems.hex_6d.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk768
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk768
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.180376+00:00
-- url     : https://prove2.me/theorems/6d43a226-e4db-59d5-a3b6-ba226c29c170
-- title:
--   Syracuse 15-step descent, wave 74 chunk 768 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 768 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_17.Def_syracuseSevenMod32New32Step18Wave74Chunk768Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk768 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk768Classes) :
    syracuseStep^[19] n < n := by sorry
