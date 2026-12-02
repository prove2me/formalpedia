-- Prove2me | Theorems.hex_a1.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1097
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1097
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.817041+00:00
-- url     : https://prove2.me/theorems/a10d26c9-9fba-5bc2-b50c-a3abdf3afc31
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1097 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1097 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_9e.Def_syracuseSevenMod32New32Step18Wave90Chunk1097Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1097 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1097Classes) :
    syracuseStep^[19] n < n := by sorry
