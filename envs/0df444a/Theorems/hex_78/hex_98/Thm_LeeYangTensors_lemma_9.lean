-- Prove2me | Theorems.hex_78.hex_98.Thm_LeeYangTensors_lemma_9
-- name    : LeeYangTensors.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:04.076761+00:00
-- url     : https://prove2.me/theorems/7898eaac-edd6-582c-8575-5ab11bdb4187
-- title:
--   Lemma 9: robustness of the Lee-Yang radius under small perturbations (corrected: $\phi\neq0$)
-- statement:
--   Let $r>1$ and $\rho=(1+r)/2$. Let $n\ge0$, let $\psi\in LY(r)$ be a normalized $n$-qubit state, and let $\phi\neq0$ be any nonzero $n$-qubit vector with
--
--   $$
--   \|\psi-\phi\|\le2^{-n/2}(1+\rho^2)^{-n/2}\exp\!\left(-\frac{n(r+1)}{r-1}\right), \tag{25}
--   $$
--
--   where $\|\cdot\|$ is the Euclidean norm on $\mathbb C^{2^n}$. Then $\phi\in LY(\rho)$.
--
--   Consequently the amplitudes of a target state in $LY(r)$ need only be specified to $\mathrm{poly}(n)$ bits of precision, at the cost of shrinking the radius to $(1+r)/2$.
--
--   Differences from the source:
--   - correction: ϕ any vector → ϕ ≠ 0; reason: for n = 0, ψ = 1 and ϕ = 0 satisfy (25) with equality (the bound is 1) but 0 ∉ LY(ρ). For n ≥ 1 the bound is < 1 = ‖ψ‖, so (25) already forces ϕ ≠ 0; the only excluded case is n = 0 with ϕ = 0, where the printed claim fails
--   - generalization: ϕ an arbitrary n-qubit state → ϕ any vector of C^{2^n}, not required to be normalized; reason: the paper uses 'state' for unnormalized tensors (e.g. Lemma 2) and the proof never uses a norm of ϕ; normalized ϕ is a special case
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 9, Eq. (25), p. 12; proof pp. 12-13

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

namespace LeeYangTensors

theorem lemma_9 {n : ℕ} (r ρ : ℝ) (hr : 1 < r) (hρ : ρ = (1 + r) / 2)
    (ψ ϕ : Tensor n) (hϕ : ϕ ≠ 0) (hnorm : ∑ x, ‖ψ x‖ ^ 2 = 1) (hψ : IsLY r ψ)
    (hclose : Real.sqrt (∑ x, ‖ψ x - ϕ x‖ ^ 2)
      ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) * (1 + ρ ^ 2) ^ (-(n : ℝ) / 2)
          * Real.exp (-((n : ℝ) * (r + 1)) / (r - 1))) :
    IsLY ρ ϕ := by sorry

end LeeYangTensors
