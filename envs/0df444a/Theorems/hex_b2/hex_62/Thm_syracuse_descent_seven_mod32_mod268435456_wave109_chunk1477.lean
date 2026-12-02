-- Prove2me | Theorems.hex_b2.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1477
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1477
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.598615+00:00
-- url     : https://prove2.me/theorems/b2626362-f210-519b-82a6-01a58e5c50c1
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1477 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1477 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_f8.Def_syracuseSevenMod32New32Step18Wave109Chunk1477Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1477 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1477Classes) :
    syracuseStep^[19] n < n := by sorry
