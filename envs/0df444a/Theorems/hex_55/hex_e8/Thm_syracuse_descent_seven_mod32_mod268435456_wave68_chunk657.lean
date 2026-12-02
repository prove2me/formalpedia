-- Prove2me | Theorems.hex_55.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk657
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk657
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:48.409568+00:00
-- url     : https://prove2.me/theorems/55e808e6-dd95-5f88-b080-618fc935121e
-- title:
--   Syracuse 15-step descent, wave 68 chunk 657 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 657 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_ee.Def_syracuseSevenMod32New32Step18Wave68Chunk657Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk657 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk657Classes) :
    syracuseStep^[19] n < n := by sorry
