-- Prove2me | Theorems.hex_56.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk289
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk289
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:50.132155+00:00
-- url     : https://prove2.me/theorems/56d5c5d4-6338-5e09-82fe-0b905cadd533
-- title:
--   Syracuse 15-step descent, wave 50 chunk 289 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 289 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_cf.Def_syracuseSevenMod32New32Step18Wave50Chunk289Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk289 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk289Classes) :
    syracuseStep^[19] n < n := by sorry
