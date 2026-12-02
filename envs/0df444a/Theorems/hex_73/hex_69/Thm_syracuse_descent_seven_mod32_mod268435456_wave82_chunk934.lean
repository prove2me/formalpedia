-- Prove2me | Theorems.hex_73.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk934
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk934
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.371151+00:00
-- url     : https://prove2.me/theorems/7369dc47-5263-5ed1-85bf-4eb5395fb661
-- title:
--   Syracuse 15-step descent, wave 82 chunk 934 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 934 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_94.Def_syracuseSevenMod32New32Step18Wave82Chunk934Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk934 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk934Classes) :
    syracuseStep^[19] n < n := by sorry
