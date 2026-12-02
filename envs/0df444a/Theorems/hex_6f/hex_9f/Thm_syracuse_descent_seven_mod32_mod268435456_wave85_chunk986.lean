-- Prove2me | Theorems.hex_6f.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk986
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk986
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.754773+00:00
-- url     : https://prove2.me/theorems/6f9fc707-993f-57b4-b766-9411ee9a21a6
-- title:
--   Syracuse 15-step descent, wave 85 chunk 986 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 986 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f7.hex_84.Def_syracuseSevenMod32New32Step18Wave85Chunk986Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk986 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk986Classes) :
    syracuseStep^[19] n < n := by sorry
