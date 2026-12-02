-- Prove2me | Theorems.hex_5c.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk105
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk105
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:02.168377+00:00
-- url     : https://prove2.me/theorems/5c78accb-84d2-5fc3-bb22-e94909487f13
-- title:
--   Syracuse 15-step descent, wave 41 chunk 105 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 105 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_f0.Def_syracuseSevenMod32New32Step18Wave41Chunk105Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk105 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk105Classes) :
    syracuseStep^[19] n < n := by sorry
