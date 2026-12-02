-- Prove2me | Theorems.hex_8b.hex_46.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk546
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk546
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.077102+00:00
-- url     : https://prove2.me/theorems/8b460a34-721e-546d-8481-77d6046c78e1
-- title:
--   Syracuse 15-step descent, wave 63 chunk 546 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 546 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_60.Def_syracuseSevenMod32New32Step18Wave63Chunk546Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk546 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk546Classes) :
    syracuseStep^[19] n < n := by sorry
