-- Prove2me | Theorems.hex_88.hex_49.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk691
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk691
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.779168+00:00
-- url     : https://prove2.me/theorems/88498528-5d92-56df-bc82-95a3bf6c8795
-- title:
--   Syracuse 15-step descent, wave 70 chunk 691 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 691 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_16.Def_syracuseSevenMod32New32Step18Wave70Chunk691Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk691 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk691Classes) :
    syracuseStep^[19] n < n := by sorry
