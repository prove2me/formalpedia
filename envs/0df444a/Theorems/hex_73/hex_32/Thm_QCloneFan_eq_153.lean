-- Prove2me | Theorems.hex_73.hex_32.Thm_QCloneFan_eq_153
-- name    : QCloneFan.eq_153
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:39.585595+00:00
-- url     : https://prove2.me/theorems/73329b3a-00bd-5f9e-8d67-b3002e119a29
-- title:
--   Eqs. (152)-(153) — F = (1 + s₁·s)/2, so F = (1 + η)/2 for a shrunk Bloch vector
-- statement:
--   For a pure qubit `|ψ⟩⟨ψ| = (I + s·σ)/2` (`|s| = 1`) and a qubit operator `ρ₁ = (I + r·σ)/2`, `F = Tr(ρ₁|ψ⟩⟨ψ|) = (1 + r·s)/2` (152); in particular for `ρ₁ = (I + η s·σ)/2`, `F = (1 + η)/2` (153).
--
--   Differences from the source:
--   - encoding: ρ₁ = (I + s₁·σ)/2, |ψ⟩⟨ψ| = (I + s_ψ·σ)/2 → blochState r, blochState s with ‖s‖ = 1; reason: the Bloch representation of (141)-(142)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.B, Eqs. (152)-(153), p. 40

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.B, Eqs. (152)-(153)** (arXiv:1301.2956v4, p. 40). For a pure qubit `|ψ⟩⟨ψ| = (I + s·σ)/2`
(`|s| = 1`) and a qubit operator `ρ₁ = (I + r·σ)/2`, `F = Tr(ρ₁|ψ⟩⟨ψ|) = (1 + r·s)/2` (152); in
particular for `ρ₁ = (I + η s·σ)/2`, `F = (1 + η)/2` (153). -/
theorem eq_153 (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) (r : EuclideanSpace ℝ (Fin 3)) (η : ℝ) :
    (blochState r * blochState s).trace = (((1 + ∑ i, r i * s i) / 2 : ℝ) : ℂ) ∧
    (blochState (η • s) * blochState s).trace = (((1 + η) / 2 : ℝ) : ℂ) := by sorry

end QCloneFan
