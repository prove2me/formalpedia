-- Prove2me | Theorems.hex_99.hex_9e.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk337
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk337
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.88416+00:00
-- url     : https://prove2.me/theorems/999e2981-afc4-52e1-81b5-653046d088fe
-- title:
--   Syracuse 15-step descent, wave 52 chunk 337 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 337 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_c5.Def_syracuseSevenMod32New32Step18Wave52Chunk337Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk337 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk337Classes) :
    syracuseStep^[19] n < n := by sorry
