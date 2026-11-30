-- Prove2me | Theorems.hex_b1.hex_11.Thm_HKOT23_precision_bootstrap
-- name    : HKOT23.precision_bootstrap
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T12:08:35.518209+00:00
-- url     : https://prove2.me/theorems/b111839a-6919-4fe4-82f7-0d4350077f88
-- title:
--   Theorem 3.3 — precision bootstrapping guarantees
-- statement:
--   A forward-query estimator attaining projective intrinsic error at most $\varepsilon_0\le1/600$ with probability greater than $0.51$ can be upgraded to error $\varepsilon$ with probability at least $1-\eta$, and mean squared error at most $(1+32\eta)\varepsilon^2$, using at most $$C(Q/\varepsilon)\log(1/\eta)$$ queries. The formal statement uses $0<\varepsilon<1$ and $0<\eta\le1/2$. This is the performance-existence formulation, not an identification with the literal program of Algorithm 1.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Theorem 3.3, PDF p.20

import Definitions.hex_2d.hex_5b.Def_HKOT23_Experiments

set_option autoImplicit false

namespace HKOT23

/-- Theorem 3.3, both success-probability and mean-square guarantees.
This is the performance-existence form; it does not identify a program with
the literal pseudocode of Algorithm 1. -/
theorem precision_bootstrap :
    ∃ C : ℝ, 0 < C ∧ ∀ d a : ℕ, 0 < d → 0 < a →
      ∀ A : Experiment d a (Unitary d),
      ∀ ψ : EuclideanSpace ℂ (Register d a), ‖ψ‖=1 →
      A.ForwardUncontrolled →
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1/600 →
      (∀ U : Unitary d, 51/100 < A.probability U ψ
        (fun V => phaseIntrinsicDistance U V ≤ ε₀)) →
      ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η ≤ 1/2 →
      ∃ B : Experiment d a (Unitary d),
        B.ForwardUncontrolled ∧
        (B.queries : ℝ) ≤ C*(A.queries:ℝ)/ε*Real.log (1/η) ∧
        ∀ U : Unitary d,
          1-η ≤ B.probability U ψ (fun V => phaseIntrinsicDistance U V ≤ ε) ∧
          B.expectation U ψ (fun V => (phaseIntrinsicDistance U V)^2) ≤
            (1+32*η)*ε^2 := by sorry

end HKOT23
