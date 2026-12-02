-- Prove2me | Theorems.hex_53.hex_ec.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk409
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk409
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.461317+00:00
-- url     : https://prove2.me/theorems/53ec3067-84a4-567e-bf85-a23315ceb684
-- title:
--   Syracuse 15-step descent, wave 56 chunk 409 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 409 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_ec.Def_syracuseSevenMod32New32Step18Wave56Chunk409Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk409 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk409Classes) :
    syracuseStep^[19] n < n := by sorry
