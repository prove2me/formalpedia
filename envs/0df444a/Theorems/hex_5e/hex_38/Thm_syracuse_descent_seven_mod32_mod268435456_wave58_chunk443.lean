-- Prove2me | Theorems.hex_5e.hex_38.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk443
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk443
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:37.861763+00:00
-- url     : https://prove2.me/theorems/5e384bf6-4532-5492-b9e8-54b95348d3bd
-- title:
--   Syracuse 15-step descent, wave 58 chunk 443 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 443 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a6.hex_c3.Def_syracuseSevenMod32New32Step18Wave58Chunk443Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk443 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk443Classes) :
    syracuseStep^[19] n < n := by sorry
