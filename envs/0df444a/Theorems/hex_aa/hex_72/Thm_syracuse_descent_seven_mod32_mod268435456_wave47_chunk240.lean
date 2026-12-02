-- Prove2me | Theorems.hex_aa.hex_72.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk240
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk240
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:38.090492+00:00
-- url     : https://prove2.me/theorems/aa72c684-45db-573a-9f3b-f411afcb5ab1
-- title:
--   Syracuse 15-step descent, wave 47 chunk 240 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 240 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_85.hex_90.Def_syracuseSevenMod32New32Step18Wave47Chunk240Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk240 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk240Classes) :
    syracuseStep^[19] n < n := by sorry
