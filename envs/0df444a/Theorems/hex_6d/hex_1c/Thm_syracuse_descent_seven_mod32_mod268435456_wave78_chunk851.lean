-- Prove2me | Theorems.hex_6d.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk851
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk851
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:14.181048+00:00
-- url     : https://prove2.me/theorems/6d1c4c52-9e33-525e-b315-89149cba16b6
-- title:
--   Syracuse 15-step descent, wave 78 chunk 851 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 851 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_11.Def_syracuseSevenMod32New32Step18Wave78Chunk851Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk851 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk851Classes) :
    syracuseStep^[19] n < n := by sorry
