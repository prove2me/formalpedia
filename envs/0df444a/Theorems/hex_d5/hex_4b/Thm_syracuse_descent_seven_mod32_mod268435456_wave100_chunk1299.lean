-- Prove2me | Theorems.hex_d5.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1299
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1299
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:01.315308+00:00
-- url     : https://prove2.me/theorems/d54b26ac-0df1-523d-bcfe-78a84db46232
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1299 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1299 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_18.Def_syracuseSevenMod32New32Step18Wave100Chunk1299Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1299 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1299Classes) :
    syracuseStep^[19] n < n := by sorry
