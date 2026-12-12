-- Prove2me | Theorems.hex_6b.hex_a1.Thm_ExPostPrivacy_cap
-- name    : ExPostPrivacy.cap
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:50:01.908389+00:00
-- url     : https://prove2.me/theorems/6ba187a3-c7f7-58ae-84d8-66b5ab53b87f
-- title:
--   From an ex-post certificate to differential privacy
-- statement:
--   An output-dependent guarantee with charge at most $\varepsilon$ and failure probability at most $\delta$ implies $(\varepsilon,\delta)$-DP.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 Definitions 2.1–2.3, Whitehouse et al. https://arxiv.org/pdf/2206.07234 Definition 2.2, Rogers et al. https://arxiv.org/pdf/2306.13824 §5

import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem cap {X Y : Type} [MeasurableSpace Y] (adj : X → X → Prop)
    (M : X → Measure Y) (e : Y → ℝ) (δ ε : ℝ)
    (hc : Certified adj M e δ) (h : ∀ y, e y ≤ ε) :
    ContinualCounting.IsApproxDP adj M ε δ := by sorry

end ExPostPrivacy
