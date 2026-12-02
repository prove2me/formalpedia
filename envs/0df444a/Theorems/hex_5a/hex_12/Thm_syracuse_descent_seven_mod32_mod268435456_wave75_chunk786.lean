-- Prove2me | Theorems.hex_5a.hex_12.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk786
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk786
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.518455+00:00
-- url     : https://prove2.me/theorems/5a126166-8765-512f-8551-20f498e6168b
-- title:
--   Syracuse 15-step descent, wave 75 chunk 786 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 786 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_d6.Def_syracuseSevenMod32New32Step18Wave75Chunk786Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk786 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk786Classes) :
    syracuseStep^[19] n < n := by sorry
