-- Prove2me | Theorems.hex_d4.hex_f2.Thm_ExPostPrivacy_whitehouse_theorem_3_6
-- name    : ExPostPrivacy.whitehouse_theorem_3_6
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:58:00.371129+00:00
-- url     : https://prove2.me/theorems/d4f2e99a-eb47-5c65-93db-0737080ec358
-- title:
--   Whitehouse Theorem 3.6 — Adaptive time-uniform privacy boundaries
-- statement:
--   For a positive sensitivity bound $D$, both the line and the Gaussian mixture give probability at most $\beta$ of ever reaching their respective privacy boundaries, including equality, at adaptively chosen times.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 3.6, pp. 6–7 and 22

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_theorem_3_6 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (a b : Vec d) (D γ β p q : ℝ) (hD : 0 < D) (hf : square (a-b) ≤ D^2)
    (hg : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : 2*p*q = Real.log (1/β)) :
    let P := sequenceLaw T B μ a
    let Q := sequenceLaw T B μ b
    Boundary T P Q (envelope D γ β) β ∧ Boundary T P Q (line D p q) β := by sorry

end ExPostPrivacy
