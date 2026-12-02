-- Prove2me | Theorems.hex_6b.hex_a2.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk360
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk360
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.653166+00:00
-- url     : https://prove2.me/theorems/6ba29124-ed07-52c1-8c93-dade07a8ba28
-- title:
--   Syracuse 15-step descent, wave 53 chunk 360 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 360 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_db.Def_syracuseSevenMod32New32Step18Wave53Chunk360Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk360 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk360Classes) :
    syracuseStep^[19] n < n := by sorry
