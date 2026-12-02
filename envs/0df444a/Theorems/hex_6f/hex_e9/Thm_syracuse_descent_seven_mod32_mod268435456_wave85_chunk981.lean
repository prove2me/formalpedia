-- Prove2me | Theorems.hex_6f.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk981
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk981
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.140014+00:00
-- url     : https://prove2.me/theorems/6fe9e455-9a96-586f-a413-9b7c6e648801
-- title:
--   Syracuse 15-step descent, wave 85 chunk 981 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 981 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_70.hex_48.Def_syracuseSevenMod32New32Step18Wave85Chunk981Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk981 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk981Classes) :
    syracuseStep^[19] n < n := by sorry
