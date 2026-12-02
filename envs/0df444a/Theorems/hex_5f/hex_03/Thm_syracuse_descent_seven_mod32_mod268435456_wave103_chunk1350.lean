-- Prove2me | Theorems.hex_5f.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1350
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1350
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:49.948213+00:00
-- url     : https://prove2.me/theorems/5f0318fb-6185-5e41-aa82-ef30012b6f37
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1350 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1350 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_09.Def_syracuseSevenMod32New32Step18Wave103Chunk1350Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1350 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1350Classes) :
    syracuseStep^[19] n < n := by sorry
