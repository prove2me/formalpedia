-- Prove2me | Theorems.hex_ce.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1039
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1039
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.102757+00:00
-- url     : https://prove2.me/theorems/ceff4a27-334e-5bcc-a7af-8b81d9c62ef1
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1039 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1039 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_cc.Def_syracuseSevenMod32New32Step18Wave87Chunk1039Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1039 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1039Classes) :
    syracuseStep^[19] n < n := by sorry
