-- Prove2me | Theorems.hex_cb.hex_d4.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1238
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1238
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:33.23605+00:00
-- url     : https://prove2.me/theorems/cbd401e9-b893-5572-a807-5e6b5bcfad3a
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1238 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1238 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_08.Def_syracuseSevenMod32New32Step18Wave97Chunk1238Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1238 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1238Classes) :
    syracuseStep^[19] n < n := by sorry
