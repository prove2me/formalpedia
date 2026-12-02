-- Prove2me | Theorems.hex_55.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk941
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk941
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:58:59.380154+00:00
-- url     : https://prove2.me/theorems/559dad03-2bde-5969-ba4b-97c769e3b74a
-- title:
--   Syracuse 15-step descent, wave 83 chunk 941 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 941 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_2a.Def_syracuseSevenMod32New32Step18Wave83Chunk941Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk941 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk941Classes) :
    syracuseStep^[19] n < n := by sorry
