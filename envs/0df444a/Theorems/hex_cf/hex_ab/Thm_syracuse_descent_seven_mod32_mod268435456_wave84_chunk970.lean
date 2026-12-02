-- Prove2me | Theorems.hex_cf.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk970
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk970
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.687316+00:00
-- url     : https://prove2.me/theorems/cfab8687-f8f9-5a03-8fae-7ad2e2135283
-- title:
--   Syracuse 15-step descent, wave 84 chunk 970 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 970 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_72.Def_syracuseSevenMod32New32Step18Wave84Chunk970Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk970 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk970Classes) :
    syracuseStep^[19] n < n := by sorry
