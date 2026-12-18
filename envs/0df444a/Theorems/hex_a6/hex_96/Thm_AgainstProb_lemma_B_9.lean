-- Prove2me | Theorems.hex_a6.hex_96.Thm_AgainstProb_lemma_B_9
-- name    : AgainstProb.lemma_B_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:24.304962+00:00
-- url     : https://prove2.me/theorems/a696d152-7372-54e0-8fb9-c986fdf49d71
-- title:
--   Lemma B.9 — for pure states ‖|ϕ⟩⟨ϕ| − |ψ⟩⟨ψ|‖₁ ≤ 2‖|ϕ⟩ − |ψ⟩‖
-- statement:
--   Let $H$ be a complex Hilbert space and $|\phi\rangle,|\psi\rangle\in H$ unit vectors. The operator $|\phi\rangle\langle\phi|-|\psi\rangle\langle\psi|$ is trace class and
--   $$\||\phi\rangle\langle\phi|-|\psi\rangle\langle\psi|\|_1\le2\||\phi\rangle-|\psi\rangle\|\quad\text{(B.45)}.$$
--
--   Differences from the source:
--   - encoding: pure states |ϕ⟩, |ψ⟩ and the projectors |ϕ⟩⟨ϕ| → unit vectors and InnerProductSpace.rankOne ℂ ϕ ϕ (z ↦ ⟨ϕ,z⟩ϕ); reason: a pure state is a unit vector; rankOne ϕ ϕ is |ϕ⟩⟨ϕ|
--   - encoding: ‖·‖₁ (trace norm) → published modulusTraceNorm, with the trace-class property stated as a conjunct; reason: the conjunct rules out the junk value of modulusTraceNorm off the trace class; the operator has rank ≤ 2
-- source:
--   arXiv:2601.18872v2, Lemma B.9, p. 27

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Lemma B.9 (arXiv:2601.18872v2, p. 27): for a Hilbert space `H` and pure states `|ϕ⟩, |ψ⟩`
(unit vectors), `‖|ϕ⟩⟨ϕ| − |ψ⟩⟨ψ|‖₁ ≤ 2 ‖|ϕ⟩ − |ψ⟩‖` (B.45); the operator is trace class. -/
theorem lemma_B_9 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ϕ ψ : H) (hϕ : ‖ϕ‖ = 1) (hψ : ‖ψ‖ = 1) :
    IsModulusTraceClass (InnerProductSpace.rankOne ℂ ϕ ϕ - InnerProductSpace.rankOne ℂ ψ ψ) ∧
      modulusTraceNorm (InnerProductSpace.rankOne ℂ ϕ ϕ - InnerProductSpace.rankOne ℂ ψ ψ) ≤
        2 * ‖ϕ - ψ‖ := by sorry

end AgainstProb
