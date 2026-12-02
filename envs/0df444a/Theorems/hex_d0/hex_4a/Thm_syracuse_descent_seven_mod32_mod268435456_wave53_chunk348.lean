-- Prove2me | Theorems.hex_d0.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk348
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk348
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.057368+00:00
-- url     : https://prove2.me/theorems/d04ab628-5cd7-55ea-b57a-f05000ddb1c5
-- title:
--   Syracuse 15-step descent, wave 53 chunk 348 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 348 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_0f.Def_syracuseSevenMod32New32Step18Wave53Chunk348Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk348 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk348Classes) :
    syracuseStep^[19] n < n := by sorry
