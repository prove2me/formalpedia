-- Prove2me | Theorems.hex_b3.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1737
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1737
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.68588+00:00
-- url     : https://prove2.me/theorems/b383201b-0792-598d-a302-e452fc339814
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1737 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1737 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_6d.Def_syracuseSevenMod32New32Step18Wave122Chunk1737Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1737 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1737Classes) :
    syracuseStep^[19] n < n := by sorry
