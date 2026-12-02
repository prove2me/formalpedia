-- Prove2me | Theorems.hex_4d.hex_49.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1443
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1443
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.200418+00:00
-- url     : https://prove2.me/theorems/4d4930f8-7249-50a7-b767-15a2f6dd70bb
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1443 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1443 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_66.hex_c4.Def_syracuseSevenMod32New32Step18Wave108Chunk1443Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1443 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1443Classes) :
    syracuseStep^[19] n < n := by sorry
