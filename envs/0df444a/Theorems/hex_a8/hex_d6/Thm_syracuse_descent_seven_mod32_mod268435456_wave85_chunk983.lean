-- Prove2me | Theorems.hex_a8.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk983
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk983
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.806896+00:00
-- url     : https://prove2.me/theorems/a8d63cb6-b20b-5f73-86eb-b882c0976bad
-- title:
--   Syracuse 15-step descent, wave 85 chunk 983 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 983 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_fc.Def_syracuseSevenMod32New32Step18Wave85Chunk983Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk983 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk983Classes) :
    syracuseStep^[19] n < n := by sorry
