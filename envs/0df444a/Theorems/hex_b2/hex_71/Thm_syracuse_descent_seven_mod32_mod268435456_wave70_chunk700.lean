-- Prove2me | Theorems.hex_b2.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk700
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk700
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:59.615944+00:00
-- url     : https://prove2.me/theorems/b271fbcd-a57b-55d4-8b08-d35b33eaf8b8
-- title:
--   Syracuse 15-step descent, wave 70 chunk 700 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 700 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_bd.Def_syracuseSevenMod32New32Step18Wave70Chunk700Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk700 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk700Classes) :
    syracuseStep^[19] n < n := by sorry
