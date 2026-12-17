-- Prove2me | Theorems.hex_a6.hex_25.Thm_Young_Hybrid_norm_pairAvgX_le
-- name    : Young.Hybrid.norm_pairAvgX_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:49.632828+00:00
-- url     : https://prove2.me/theorems/a625f6dd-8279-5371-a862-39948c4717a4
-- title:
--   Bounding a conductor average
-- statement:
--   **Bounding a conductor average**, with the kernel written in the variables $(\gamma , \psi _1, \psi _2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairAvgBound`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairAvgBound.lean#L132-L183

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_pairAvgX_le {R r' : ℕ} [NeZero R] [NeZero r'] (hr : r' ∣ R)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ)
    (n₁ n₂ : DirichletCharacter ℂ R → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ (γ : DirichletCharacter ℂ R)
      (w₁ w₂ : DirichletCharacter ℂ r' → ℂ), (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) →
      ‖∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ * H γ ψ₁ ψ₂‖ ≤
        B * Real.sqrt (∑ ψ, n₁ (γ * changeLevel hr ψ) ^ 2) *
          Real.sqrt (∑ ψ, n₂ (γ * changeLevel hr ψ) ^ 2)) :
    ‖pairAvgX H‖ ≤ (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * B *
      Real.sqrt (∑ ν, n₁ ν ^ 2) * Real.sqrt (∑ ν, n₂ ν ^ 2) := by sorry
