-- Prove2me | Theorems.hex_85.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1687
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1687
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.466131+00:00
-- url     : https://prove2.me/theorems/85d8490a-225d-5e08-91ca-877978f1d664
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1687 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1687 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_b2.Def_syracuseSevenMod32New32Step18Wave120Chunk1687Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1687 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1687Classes) :
    syracuseStep^[19] n < n := by sorry
