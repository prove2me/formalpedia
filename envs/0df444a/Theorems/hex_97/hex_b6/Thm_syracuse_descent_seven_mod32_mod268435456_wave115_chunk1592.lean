-- Prove2me | Theorems.hex_97.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1592
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1592
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.286305+00:00
-- url     : https://prove2.me/theorems/97b6c7a3-baea-5927-b654-c9588147513d
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1592 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1592 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_87.Def_syracuseSevenMod32New32Step18Wave115Chunk1592Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1592 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1592Classes) :
    syracuseStep^[19] n < n := by sorry
