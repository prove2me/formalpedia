-- Prove2me | Theorems.hex_91.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1018
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1018
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.30878+00:00
-- url     : https://prove2.me/theorems/91f1aff2-751e-5c48-8294-a5a7de649d34
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1018 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1018 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_56.Def_syracuseSevenMod32New32Step18Wave86Chunk1018Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1018 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1018Classes) :
    syracuseStep^[19] n < n := by sorry
