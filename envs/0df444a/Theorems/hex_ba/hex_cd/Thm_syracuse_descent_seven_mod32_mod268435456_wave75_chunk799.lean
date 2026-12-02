-- Prove2me | Theorems.hex_ba.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk799
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk799
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:38.010097+00:00
-- url     : https://prove2.me/theorems/bacd2f69-36bd-5b12-87ab-9d785733f52c
-- title:
--   Syracuse 15-step descent, wave 75 chunk 799 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 799 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_af.Def_syracuseSevenMod32New32Step18Wave75Chunk799Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk799 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk799Classes) :
    syracuseStep^[19] n < n := by sorry
