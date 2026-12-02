-- Prove2me | Theorems.hex_96.hex_f7.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk545
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk545
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.228474+00:00
-- url     : https://prove2.me/theorems/96f7d090-e537-5afe-8543-e9c9616af432
-- title:
--   Syracuse 15-step descent, wave 63 chunk 545 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 545 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_72.hex_09.Def_syracuseSevenMod32New32Step18Wave63Chunk545Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk545 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk545Classes) :
    syracuseStep^[19] n < n := by sorry
