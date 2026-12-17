-- Prove2me | Theorems.hex_7b.hex_86.Thm_Young_Hybrid_pairAvgX_congr
-- name    : Young.Hybrid.pairAvgX_congr
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:28.383531+00:00
-- url     : https://prove2.me/theorems/7b8672b7-40ba-5291-a2e8-81c99d344cd7
-- title:
--   Only the pairs with psi1psi2 primitive count
-- statement:
--   Only the pairs with $\psi ̄_1\psi _2$ primitive count.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairAvgBound`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairAvgBound.lean#L103-L130

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.pairAvgX_congr {R r' : ℕ} [NeZero r']
    {H H' : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ}
    (h : ∀ γ ψ₁ ψ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → H γ ψ₁ ψ₂ = H' γ ψ₁ ψ₂) :
    pairAvgX H = pairAvgX H' := by sorry
