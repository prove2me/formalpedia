-- Prove2me | Theorems.hex_53.hex_f2.Thm_ExPostPrivacy_whitehouse_lemma_B_5
-- name    : ExPostPrivacy.whitehouse_lemma_B_5
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:56:00.959682+00:00
-- url     : https://prove2.me/theorems/53f2d147-fc4b-50bb-8e8d-8e913fe20962
-- title:
--   Whitehouse Lemma B.5 — Adaptive prefix density
-- statement:
--   Relative to the common walk that starts at $N(0,t_0 I)$ and steps with variance $t_{i-1}-t_i$, the observed prefix has density $\phi_{a,t_n}(y_n)/\phi_{0,t_0}(y_0)$. Here $\phi_{a,t}$ is the Gaussian density of mean $a$ and covariance $tI$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma B.5, pp. 19–20, common reference form

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_B_5 {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) (n : ℕ) :
    (sequenceLaw T B μ a).map (clip n) =
      (referenceLaw T n).withDensity (fun y => ENNReal.ofReal
        (normalAt a (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0))) := by sorry

end ExPostPrivacy
