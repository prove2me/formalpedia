-- Prove2me | Theorems.hex_68.hex_35.Thm_SublinearPauli_Fidelity_density_argmax
-- name    : SublinearPauli.Fidelity.density_argmax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:55.316774+00:00
-- url     : https://prove2.me/theorems/68353ae4-29ce-5b0b-b94b-4f72c62fdbbb
-- title:
--   Continuous functions attain their maximum on density matrices
-- statement:
--   Let $N\ge0$ and let $f$ be a continuous real-valued function on $2^N\times2^N$ complex matrices. Then there is a density matrix $\sigma$ (positive semidefinite with trace one) such that
--
--   $$f(\tau)\le f(\sigma)\quad\text{for every density matrix }\tau.$$
--
--   The set $D(\mathbb C^d)$ of density matrices is nonempty, closed and bounded, hence compact; this justifies the maxima $\max_{\sigma\in D(\mathbb C^d)}$ in Theorems 2–3 and Lemma 4.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, Theorem 2 and Lemma 4 (maxima over D(C^d), pp.12, 15); compactness of the state space

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Every continuous real function on operators attains its maximum over the (compact) set of
density matrices. -/
theorem density_argmax {N : ℕ} (f : Op N → ℝ) (hf : Continuous f) :
    ∃ σ : Op N, WildeQIT.IsDensityOperator σ ∧
      ∀ τ : Op N, WildeQIT.IsDensityOperator τ → f τ ≤ f σ := by sorry

end SublinearPauli.Fidelity
