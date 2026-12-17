-- Prove2me | Theorems.hex_9f.hex_1f.Thm_OracleDistill_lemma_2
-- name    : OracleDistill.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:21.52743+00:00
-- url     : https://prove2.me/theorems/9f1fffac-19cb-59ef-a664-c70a2a4ec919
-- title:
--   Lemma 2 — pure-state trace distance formula and Euclidean bound
-- statement:
--   (Trace distance between pure states; arXiv:2609.31596v1, Lemma 2, p. 30). For any pure states `|ψ⟩` and `|ϕ⟩`, `‖|ψ⟩⟨ψ| − |ϕ⟩⟨ϕ|‖₁ = 2√(1 − |⟨ψ|ϕ⟩|²) ≤ 2‖|ψ⟩ − |ϕ⟩‖₂` (A3).
--
--   Differences from the source:
--   - encoding: pure states |ψ⟩, |ϕ⟩ → unit vectors ψ, φ : ι → ℂ over a finite basis ι; reason: finite-dimensional Hilbert space; same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 2, p. 30

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 2** (Trace distance between pure states; arXiv:2609.31596v1, Lemma 2, p. 30). For any
pure states `|ψ⟩` and `|ϕ⟩`,
`‖|ψ⟩⟨ψ| − |ϕ⟩⟨ϕ|‖₁ = 2√(1 − |⟨ψ|ϕ⟩|²) ≤ 2‖|ψ⟩ − |ϕ⟩‖₂` (A3). -/
theorem lemma_2 {ι : Type} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ) (hψ : IsUnitVec ψ)
    (hφ : IsUnitVec φ) :
    traceNorm (proj ψ - proj φ) = 2 * Real.sqrt (1 - ‖ip ψ φ‖ ^ 2) ∧
      2 * Real.sqrt (1 - ‖ip ψ φ‖ ^ 2) ≤ 2 * vnorm (ψ - φ) := by sorry

end OracleDistill
