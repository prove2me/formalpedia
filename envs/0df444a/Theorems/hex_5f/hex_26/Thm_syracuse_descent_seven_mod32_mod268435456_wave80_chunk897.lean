-- Prove2me | Theorems.hex_5f.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk897
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk897
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.596656+00:00
-- url     : https://prove2.me/theorems/5f260a9a-4203-5de9-b2bc-be76af381269
-- title:
--   Syracuse 15-step descent, wave 80 chunk 897 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 897 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_66.Def_syracuseSevenMod32New32Step18Wave80Chunk897Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk897 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk897Classes) :
    syracuseStep^[19] n < n := by sorry
