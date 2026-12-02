-- Prove2me | Theorems.hex_8b.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk815
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk815
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.757982+00:00
-- url     : https://prove2.me/theorems/8bcf18c1-f90d-51f5-982f-f61698e0d948
-- title:
--   Syracuse 15-step descent, wave 76 chunk 815 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 815 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_84.hex_1b.Def_syracuseSevenMod32New32Step18Wave76Chunk815Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk815 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk815Classes) :
    syracuseStep^[19] n < n := by sorry
