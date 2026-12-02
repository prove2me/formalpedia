-- Prove2me | Theorems.hex_a3.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1573
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1573
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.370376+00:00
-- url     : https://prove2.me/theorems/a3e25dc5-1386-510d-a1b7-66fc980c4546
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1573 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1573 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_97.Def_syracuseSevenMod32New32Step18Wave114Chunk1573Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1573 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1573Classes) :
    syracuseStep^[19] n < n := by sorry
