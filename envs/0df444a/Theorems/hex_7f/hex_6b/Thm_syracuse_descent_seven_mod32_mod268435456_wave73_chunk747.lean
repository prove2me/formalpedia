-- Prove2me | Theorems.hex_7f.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk747
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk747
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:39.580011+00:00
-- url     : https://prove2.me/theorems/7f6b083a-876f-5736-9947-dff99c1e5c9a
-- title:
--   Syracuse 15-step descent, wave 73 chunk 747 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 747 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_ed.Def_syracuseSevenMod32New32Step18Wave73Chunk747Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk747 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk747Classes) :
    syracuseStep^[19] n < n := by sorry
