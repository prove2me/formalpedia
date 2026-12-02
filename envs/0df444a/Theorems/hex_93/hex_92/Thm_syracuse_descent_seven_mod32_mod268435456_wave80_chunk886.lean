-- Prove2me | Theorems.hex_93.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk886
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk886
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.583487+00:00
-- url     : https://prove2.me/theorems/9392fa3e-f829-50bc-8d87-f9e9beebfc78
-- title:
--   Syracuse 15-step descent, wave 80 chunk 886 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 886 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_13.Def_syracuseSevenMod32New32Step18Wave80Chunk886Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk886 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk886Classes) :
    syracuseStep^[19] n < n := by sorry
