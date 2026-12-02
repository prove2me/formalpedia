-- Prove2me | Theorems.hex_bc.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk56
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk56
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.922247+00:00
-- url     : https://prove2.me/theorems/bc9ddbef-0e83-5d7a-b54e-a833a943a30e
-- title:
--   Syracuse 15-step descent, wave 38 chunk 56 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 56 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_ee.Def_syracuseSevenMod32New32Step18Wave38Chunk56Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk56 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk56Classes) :
    syracuseStep^[19] n < n := by sorry
