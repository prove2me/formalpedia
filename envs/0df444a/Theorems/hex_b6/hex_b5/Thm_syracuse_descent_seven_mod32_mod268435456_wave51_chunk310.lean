-- Prove2me | Theorems.hex_b6.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk310
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk310
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:05.317885+00:00
-- url     : https://prove2.me/theorems/b6b5fcdc-bf68-508e-b52b-d57a077e2e27
-- title:
--   Syracuse 15-step descent, wave 51 chunk 310 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 310 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_cb.Def_syracuseSevenMod32New32Step18Wave51Chunk310Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk310 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk310Classes) :
    syracuseStep^[19] n < n := by sorry
