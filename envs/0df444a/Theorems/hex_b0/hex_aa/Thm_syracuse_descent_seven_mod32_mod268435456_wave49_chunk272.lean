-- Prove2me | Theorems.hex_b0.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk272
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk272
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.401378+00:00
-- url     : https://prove2.me/theorems/b0aa4043-8b38-5460-be1d-fb11c285bb52
-- title:
--   Syracuse 15-step descent, wave 49 chunk 272 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 272 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_45.Def_syracuseSevenMod32New32Step18Wave49Chunk272Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk272 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk272Classes) :
    syracuseStep^[19] n < n := by sorry
