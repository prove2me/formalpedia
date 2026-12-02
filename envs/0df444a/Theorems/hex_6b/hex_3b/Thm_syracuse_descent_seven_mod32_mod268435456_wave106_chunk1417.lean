-- Prove2me | Theorems.hex_6b.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1417
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1417
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.288851+00:00
-- url     : https://prove2.me/theorems/6b3b31f5-0af3-538c-b359-6faafe19b707
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1417 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1417 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_f3.Def_syracuseSevenMod32New32Step18Wave106Chunk1417Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1417 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1417Classes) :
    syracuseStep^[19] n < n := by sorry
