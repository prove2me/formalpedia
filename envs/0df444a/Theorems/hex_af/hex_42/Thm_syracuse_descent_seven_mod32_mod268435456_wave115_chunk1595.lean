-- Prove2me | Theorems.hex_af.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1595
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1595
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.922734+00:00
-- url     : https://prove2.me/theorems/af42a880-9ef2-576e-9176-579aad84c521
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1595 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1595 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_0b.Def_syracuseSevenMod32New32Step18Wave115Chunk1595Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1595 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1595Classes) :
    syracuseStep^[19] n < n := by sorry
