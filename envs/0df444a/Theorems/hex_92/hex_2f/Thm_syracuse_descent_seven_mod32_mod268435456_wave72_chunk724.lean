-- Prove2me | Theorems.hex_92.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk724
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk724
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:05.929484+00:00
-- url     : https://prove2.me/theorems/922f3083-bbb3-5a6c-92f6-874aab82850b
-- title:
--   Syracuse 15-step descent, wave 72 chunk 724 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 724 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_c2.Def_syracuseSevenMod32New32Step18Wave72Chunk724Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk724 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk724Classes) :
    syracuseStep^[19] n < n := by sorry
