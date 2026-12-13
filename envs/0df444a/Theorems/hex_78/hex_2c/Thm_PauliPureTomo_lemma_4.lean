-- Prove2me | Theorems.hex_78.hex_2c.Thm_PauliPureTomo_lemma_4
-- name    : PauliPureTomo.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:13.849652+00:00
-- url     : https://prove2.me/theorems/782c9977-bb79-5d8c-a1e0-bfc5790595ff
-- title:
--   Lemma 4 — optimal gluing of two branch estimates
-- statement:
--   Let $\psi$ be a unit vector on $m+1$ qubits with branch weights $w_b=\|(\langle b|\otimes I)\psi\|^2$ and normalized branches $|\psi_b\rangle$ ($b\in\{0,1\}$); in the tree of the paper $\psi=|\psi_x\rangle$, $w_b=p_{xb}/p_x$ and $|\psi_b\rangle=|\psi_{xb}\rangle$. Let $|\hat\psi_0\rangle,|\hat\psi_1\rangle$ be $m$-qubit pure states and $a_0,a_1\ge0$ with $d_F(|\hat\psi_b\rangle,|\psi_b\rangle)\le\sqrt{a_b}$ whenever $w_b>0$. Then there are $\hat\alpha_0,\hat\alpha_1\in\mathbb C$ with $|\hat\alpha_0|^2+|\hat\alpha_1|^2=1$ and
--   $$d_F\big(\hat\alpha_0|0\rangle\otimes|\hat\psi_0\rangle+\hat\alpha_1|1\rangle\otimes|\hat\psi_1\rangle,\;|\psi\rangle\big)\le\sqrt{w_0a_0+w_1a_1}.$$
--
--   Differences from the source:
--   - generalization: the node $|\psi_x\rangle$ of the tree of an $n$-qubit $|\psi\rangle$, weights $p_{xb}/p_x$ and children $|\psi_{xb}\rangle$ → any unit $(m+1)$-qubit vector $\psi$ with its branch weights $w_b$ and normalized branches; reason: every $|\psi_x\rangle$ is such a vector with $w_b=p_{xb}/p_x$ and branches $|\psi_{xb}\rangle$ up to a phase, and $d_F$ is phase-invariant; conversely every unit vector is the root of its own tree
--   - encoding: hypotheses on both children, $\sqrt{a_b}$ with $a_b$ implicit, estimates $|\hat\psi_{xb}\rangle$ → hypothesis only for children with $w_b>0$; $a_b\ge0$; estimates are unit vectors; reason: $|\psi_{xb}\rangle$ is undefined when $p_{xb}=0$; $\sqrt{a_b}$ presupposes $a_b\ge0$; estimates of states are states
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 4, p. 7

import Mathlib
import Definitions.hex_73.hex_15.Def_PauliPureTomo_condState

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 4 (optimal gluing), arXiv:2601.04444v2, p. 7, for an arbitrary `(m+1)`-qubit unit
vector `ψ = |ψ_x⟩` with branch weights `w_b = p_{xb}/p_x` and normalized branches
`|ψ_{xb}⟩` (`branchState`). -/
theorem lemma_4 {m : ℕ} (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) (φ₀ φ₁ : Vec m)
    (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁) (a₀ a₁ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (h₀ : 0 < branchWeight ψ false → dF φ₀ (branchState ψ false) ≤ Real.sqrt a₀)
    (h₁ : 0 < branchWeight ψ true → dF φ₁ (branchState ψ true) ≤ Real.sqrt a₁) :
    ∃ c₀ c₁ : ℂ, Complex.normSq c₀ + Complex.normSq c₁ = 1 ∧
      dF (glue c₀ c₁ φ₀ φ₁) ψ ≤
        Real.sqrt (branchWeight ψ false * a₀ + branchWeight ψ true * a₁) := by sorry

end PauliPureTomo
