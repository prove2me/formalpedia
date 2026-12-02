-- Prove2me | Theorems.hex_99.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1174
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1174
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.85815+00:00
-- url     : https://prove2.me/theorems/99650422-eb8b-5acb-96b0-54730371ba41
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1174 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1174 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_29.Def_syracuseSevenMod32New32Step18Wave94Chunk1174Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1174 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1174Classes) :
    syracuseStep^[19] n < n := by sorry
