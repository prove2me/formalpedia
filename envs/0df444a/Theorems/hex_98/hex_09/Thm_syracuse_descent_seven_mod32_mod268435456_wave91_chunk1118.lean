-- Prove2me | Theorems.hex_98.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1118
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1118
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:09.229873+00:00
-- url     : https://prove2.me/theorems/9809b356-9686-5529-b006-cb00d66a9db8
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1118 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1118 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bc.hex_1e.Def_syracuseSevenMod32New32Step18Wave91Chunk1118Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1118 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1118Classes) :
    syracuseStep^[19] n < n := by sorry
