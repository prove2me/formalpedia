-- Prove2me | Theorems.hex_86.hex_0e.Thm_Young_Hybrid_sum_mul_changeLevel_eq_avg
-- name    : Young.Hybrid.sum_mul_changeLevel_eq_avg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:38.136984+00:00
-- url     : https://prove2.me/theorems/860e9f19-34be-5b55-b46f-e53b6127eb7d
-- title:
--   Averaging over gamma
-- statement:
--   Averaging over $\gamma $: $Σ_{\chi _1} Σ_\psi  F(\chi _1, \chi _1\psi ) = |G_r|^{-1} Σ_\gamma  Σ_{\psi _1, \psi _2} F(\gamma \psi _1, \gamma \psi _2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `CharPairs`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharPairs.lean#L49-L71

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q r : ℕ} [NeZero q] [NeZero r]

theorem Young.Hybrid.sum_mul_changeLevel_eq_avg (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
          F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by sorry
