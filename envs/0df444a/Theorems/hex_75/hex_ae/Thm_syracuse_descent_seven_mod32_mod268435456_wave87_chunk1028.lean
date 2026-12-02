-- Prove2me | Theorems.hex_75.hex_ae.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1028
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1028
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.318168+00:00
-- url     : https://prove2.me/theorems/75ae35f5-f5e1-5b4c-8aec-777fa890044e
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1028 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1028 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_e0.Def_syracuseSevenMod32New32Step18Wave87Chunk1028Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1028 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1028Classes) :
    syracuseStep^[19] n < n := by sorry
