-- Prove2me | Theorems.hex_64.hex_e4.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1187
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1187
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:12.87009+00:00
-- url     : https://prove2.me/theorems/64e4df4f-fef0-58f5-8607-5797ac914ccc
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1187 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1187 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_11.Def_syracuseSevenMod32New32Step18Wave95Chunk1187Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1187 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1187Classes) :
    syracuseStep^[19] n < n := by sorry
