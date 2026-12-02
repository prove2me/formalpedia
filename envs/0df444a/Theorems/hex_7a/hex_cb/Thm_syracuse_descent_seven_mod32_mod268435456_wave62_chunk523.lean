-- Prove2me | Theorems.hex_7a.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk523
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk523
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.994938+00:00
-- url     : https://prove2.me/theorems/7acb8080-413f-507a-b895-b4fe63cad049
-- title:
--   Syracuse 15-step descent, wave 62 chunk 523 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 523 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_d7.Def_syracuseSevenMod32New32Step18Wave62Chunk523Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk523 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk523Classes) :
    syracuseStep^[19] n < n := by sorry
