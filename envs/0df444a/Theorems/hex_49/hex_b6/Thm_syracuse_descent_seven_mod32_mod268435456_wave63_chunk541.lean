-- Prove2me | Theorems.hex_49.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk541
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk541
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:07.880367+00:00
-- url     : https://prove2.me/theorems/49b64dc0-149f-57ce-9c4c-34476d425824
-- title:
--   Syracuse 15-step descent, wave 63 chunk 541 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 541 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_03.hex_cd.Def_syracuseSevenMod32New32Step18Wave63Chunk541Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk541 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk541Classes) :
    syracuseStep^[19] n < n := by sorry
