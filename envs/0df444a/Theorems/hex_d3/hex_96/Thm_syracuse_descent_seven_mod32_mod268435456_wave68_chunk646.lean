-- Prove2me | Theorems.hex_d3.hex_96.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk646
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk646
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.698482+00:00
-- url     : https://prove2.me/theorems/d396f71d-29ec-5385-9f03-7db127a562d9
-- title:
--   Syracuse 15-step descent, wave 68 chunk 646 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 646 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_ff.Def_syracuseSevenMod32New32Step18Wave68Chunk646Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk646 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk646Classes) :
    syracuseStep^[19] n < n := by sorry
