-- Prove2me | Theorems.hex_6f.hex_7f.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk234
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk234
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:38.106069+00:00
-- url     : https://prove2.me/theorems/6f7ff8a0-2685-5ac5-ae89-76a5db3be90d
-- title:
--   Syracuse 15-step descent, wave 47 chunk 234 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 234 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_ab.Def_syracuseSevenMod32New32Step18Wave47Chunk234Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk234 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk234Classes) :
    syracuseStep^[19] n < n := by sorry
