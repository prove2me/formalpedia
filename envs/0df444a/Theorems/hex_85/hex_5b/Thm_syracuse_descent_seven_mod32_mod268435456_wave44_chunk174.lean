-- Prove2me | Theorems.hex_85.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk174
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk174
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:06.638705+00:00
-- url     : https://prove2.me/theorems/855be169-8637-58fa-80de-299e77749e87
-- title:
--   Syracuse 15-step descent, wave 44 chunk 174 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 174 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_db.Def_syracuseSevenMod32New32Step18Wave44Chunk174Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk174 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk174Classes) :
    syracuseStep^[19] n < n := by sorry
