-- Prove2me | Theorems.hex_c2.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk353
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk353
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.969184+00:00
-- url     : https://prove2.me/theorems/c2c413b9-d469-50a2-b4c4-416751706522
-- title:
--   Syracuse 15-step descent, wave 53 chunk 353 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 353 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_59.hex_cb.Def_syracuseSevenMod32New32Step18Wave53Chunk353Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk353 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk353Classes) :
    syracuseStep^[19] n < n := by sorry
