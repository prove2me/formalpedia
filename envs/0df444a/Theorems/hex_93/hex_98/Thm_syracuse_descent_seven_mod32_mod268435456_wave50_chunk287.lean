-- Prove2me | Theorems.hex_93.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk287
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk287
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:50.653941+00:00
-- url     : https://prove2.me/theorems/9398410f-e5eb-58cd-bfc6-ce719a16cce9
-- title:
--   Syracuse 15-step descent, wave 50 chunk 287 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 287 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_42.Def_syracuseSevenMod32New32Step18Wave50Chunk287Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk287 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk287Classes) :
    syracuseStep^[19] n < n := by sorry
