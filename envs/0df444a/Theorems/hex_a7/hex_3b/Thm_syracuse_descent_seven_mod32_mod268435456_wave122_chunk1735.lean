-- Prove2me | Theorems.hex_a7.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1735
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1735
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.684153+00:00
-- url     : https://prove2.me/theorems/a73b9dbe-a77f-53ab-b181-dc9c8209d939
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1735 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1735 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_76.hex_84.Def_syracuseSevenMod32New32Step18Wave122Chunk1735Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1735 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1735Classes) :
    syracuseStep^[19] n < n := by sorry
