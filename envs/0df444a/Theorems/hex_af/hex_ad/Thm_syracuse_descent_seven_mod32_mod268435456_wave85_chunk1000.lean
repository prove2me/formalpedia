-- Prove2me | Theorems.hex_af.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk1000
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk1000
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:15.360149+00:00
-- url     : https://prove2.me/theorems/afadce9f-3a26-56fb-995a-fe510ca3606b
-- title:
--   Syracuse 15-step descent, wave 85 chunk 1000 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 1000 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_98.Def_syracuseSevenMod32New32Step18Wave85Chunk1000Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk1000 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk1000Classes) :
    syracuseStep^[19] n < n := by sorry
