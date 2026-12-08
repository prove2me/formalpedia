-- Prove2me | Theorems.hex_70.hex_c4.Thm_GaussFlowTest_corollary_E_10
-- name    : GaussFlowTest.corollary_E_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:20.496012+00:00
-- url     : https://prove2.me/theorems/70c4ec26-6489-519e-87d3-b48d29dc451c
-- title:
--   Corollary E.10 — on the full Fock space, critical points with $R>0$ have negative curvature; the local minima are the targets
-- statement:
--   For every $n$ and either fermionic two-copy test ($R_{GF,2}$ with $G_F$, $R_{S,2}$ with $S$) on the full Fock space: every critical point on the unit sphere with positive rejection admits a smooth curve of unit vectors along which the rejection has a strictly negative second derivative, and the local minima of the rejection on the unit sphere are exactly the target states.
--
--   Differences from the source: none.
-- source:
--   arXiv:2609.40270v1, Corollary E.10, p. 54

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Corollary E.10** (unpromised fermionic landscape), arXiv:2609.40270v1, p. 54.
For either fermionic two-copy test on the full Fock space, every critical point with positive
rejection admits a smooth path of normalized states with strictly negative second derivative of the
rejection, and the local minima of the rejection on the unit sphere are exactly the targets. -/
theorem corollary_E_10 (n : ℕ) :
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → IsSphereCritical (rejProb (testGf n)) ψ →
      0 < rejProb (testGf n) ψ → HasNegCurvatureCurve ⊤ (rejProb (testGf n)) ψ) ∧
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 →
      (IsLocalMinOn (rejProb (testGf n)) {φ | ‖φ‖ = 1} ψ ↔ ψ ∈ Gf n)) ∧
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → IsSphereCritical (rejProb (testS2 n)) ψ →
      0 < rejProb (testS2 n) ψ → HasNegCurvatureCurve ⊤ (rejProb (testS2 n)) ψ) ∧
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 →
      (IsLocalMinOn (rejProb (testS2 n)) {φ | ‖φ‖ = 1} ψ ↔ ψ ∈ slaterSet n)) := by sorry

end GaussFlowTest
