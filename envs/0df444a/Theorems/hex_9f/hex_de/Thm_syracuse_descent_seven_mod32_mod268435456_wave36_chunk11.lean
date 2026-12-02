-- Prove2me | Theorems.hex_9f.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk11
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk11
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:35.417342+00:00
-- url     : https://prove2.me/theorems/9fdec3a9-1543-54a3-ba49-5381ba6a4b93
-- title:
--   Syracuse 15-step descent, wave 36 chunk 11 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 11 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_c5.Def_syracuseSevenMod32New32Step18Wave36Chunk11Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk11 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk11Classes) :
    syracuseStep^[19] n < n := by sorry
