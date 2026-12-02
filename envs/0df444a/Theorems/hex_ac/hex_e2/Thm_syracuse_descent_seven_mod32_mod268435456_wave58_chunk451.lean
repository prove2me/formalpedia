-- Prove2me | Theorems.hex_ac.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk451
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk451
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.355745+00:00
-- url     : https://prove2.me/theorems/ace215bf-b36e-5220-9b8b-dc20c103e017
-- title:
--   Syracuse 15-step descent, wave 58 chunk 451 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 451 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_06.Def_syracuseSevenMod32New32Step18Wave58Chunk451Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk451 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk451Classes) :
    syracuseStep^[19] n < n := by sorry
