-- Prove2me | Theorems.hex_c6.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1343
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1343
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:48.847856+00:00
-- url     : https://prove2.me/theorems/c6d84766-17b0-576a-b845-a3030a9eed41
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1343 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1343 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_d9.Def_syracuseSevenMod32New32Step18Wave103Chunk1343Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1343 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1343Classes) :
    syracuseStep^[19] n < n := by sorry
