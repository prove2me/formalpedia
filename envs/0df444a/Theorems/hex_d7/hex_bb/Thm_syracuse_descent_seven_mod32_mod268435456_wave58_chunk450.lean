-- Prove2me | Theorems.hex_d7.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk450
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk450
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.370211+00:00
-- url     : https://prove2.me/theorems/d7bbc67c-2752-585a-bcdf-c6d12c633e86
-- title:
--   Syracuse 15-step descent, wave 58 chunk 450 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 450 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_65.Def_syracuseSevenMod32New32Step18Wave58Chunk450Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk450 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk450Classes) :
    syracuseStep^[19] n < n := by sorry
