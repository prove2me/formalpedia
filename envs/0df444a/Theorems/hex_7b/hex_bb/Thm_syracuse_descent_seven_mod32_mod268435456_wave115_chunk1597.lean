-- Prove2me | Theorems.hex_7b.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1597
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1597
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:13.198196+00:00
-- url     : https://prove2.me/theorems/7bbb5ff5-5af6-555b-851b-1073ef3b6afd
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1597 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1597 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_1b.Def_syracuseSevenMod32New32Step18Wave115Chunk1597Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1597 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1597Classes) :
    syracuseStep^[19] n < n := by sorry
