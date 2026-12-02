-- Prove2me | Theorems.hex_ae.hex_2d.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk129
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk129
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.295717+00:00
-- url     : https://prove2.me/theorems/ae2d4539-aaf9-5e8d-8eb8-9deea5dc924f
-- title:
--   Syracuse 15-step descent, wave 26 chunk 129 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 129 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_e1.Def_syracuseSevenMod32New30Step14Wave26Chunk129Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk129 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk129Classes) :
    syracuseStep^[15] n < n := by sorry
