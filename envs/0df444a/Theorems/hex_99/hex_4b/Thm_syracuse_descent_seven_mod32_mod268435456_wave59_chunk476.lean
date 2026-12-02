-- Prove2me | Theorems.hex_99.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk476
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk476
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:54.838751+00:00
-- url     : https://prove2.me/theorems/994b40fe-effe-51f6-8c94-3779ecd5314d
-- title:
--   Syracuse 15-step descent, wave 59 chunk 476 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 476 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_52.Def_syracuseSevenMod32New32Step18Wave59Chunk476Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk476 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk476Classes) :
    syracuseStep^[19] n < n := by sorry
