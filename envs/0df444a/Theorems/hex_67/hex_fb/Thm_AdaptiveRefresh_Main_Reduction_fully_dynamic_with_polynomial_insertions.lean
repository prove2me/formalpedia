-- Prove2me | Theorems.hex_67.hex_fb.Thm_AdaptiveRefresh_Main_Reduction_fully_dynamic_with_polynomial_insertions
-- name    : AdaptiveRefresh.Main.Reduction.fully_dynamic_with_polynomial_insertions
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T00:37:19.562092+00:00
-- url     : https://prove2.me/theorems/67fbe31c-6fb0-5a29-9933-93dea0d4441c
-- title:
--   Fully dynamic spectral sparsification in a preserved polynomial weight band
-- statement:
--   Assume the fully dynamic polynomial-weight-range result. If the initial graph and every insertion offered by the strategy satisfy the same fixed polynomial interval, one finite online program satisfies the original termination and spectral sparsification success predicate with the stated probability and resource bounds.
-- source:
--   https://arxiv.org/pdf/2004.08432#page=24

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction MeasureTheory

theorem AdaptiveRefresh.Main.Reduction.fully_dynamic_with_polynomial_insertions (hPoly : FullyDynamicPolynomialWeightRange) (h r : ℕ)
    (c : ℝ) (hc : 0 < c) :
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound r n G →
        PolynomialWeightRange r n G → T ≤ (n + m + 2) ^ h → Measurable S →
        (∀ (hist : History) (id u v : ℕ) (w : ℝ),
          S hist = ([0,id,u,v],[w]) →
          (((max 2 n : ℕ) : ℝ) ^ r)⁻¹ ≤ w ∧ w ≤ ((max 2 n : ℕ) : ℝ) ^ r) →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | Successful P B n m r T ε G false S (SpectralApprox n ε) ω} := by sorry
