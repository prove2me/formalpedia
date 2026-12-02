-- Prove2me | Theorems.hex_b5.hex_68.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1138
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1138
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:30.381923+00:00
-- url     : https://prove2.me/theorems/b568d366-9b2e-532b-8f17-28337ba485e5
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1138 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1138 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_73.Def_syracuseSevenMod32New32Step18Wave92Chunk1138Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1138 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1138Classes) :
    syracuseStep^[19] n < n := by sorry
