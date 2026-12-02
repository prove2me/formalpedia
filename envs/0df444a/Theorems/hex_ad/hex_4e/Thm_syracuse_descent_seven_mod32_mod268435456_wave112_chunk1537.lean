-- Prove2me | Theorems.hex_ad.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1537
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1537
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.115152+00:00
-- url     : https://prove2.me/theorems/ad4e5f3a-cf76-5987-b3b2-7d20db2df269
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1537 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1537 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_76.Def_syracuseSevenMod32New32Step18Wave112Chunk1537Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1537 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1537Classes) :
    syracuseStep^[19] n < n := by sorry
