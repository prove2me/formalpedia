-- Prove2me | Theorems.hex_84.hex_13.Thm_HarrisonReimanRBM_Orthant_future_indep_naturalFiltration
-- name    : HarrisonReimanRBM.Orthant.future_indep_naturalFiltration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:58.20714+00:00
-- url     : https://prove2.me/theorems/8413e9fa-f53d-5509-bd6f-9f111fb95254
-- title:
--   Future increments of the driving Brownian motion are independent of $\mathcal F_s$
-- statement:
--   Let $X(t)=X_0+\xi(t)$ where $\xi$ is a $K$-dimensional Brownian motion started at $0$ with drift $b$ and covariance $A$ (`Reiman84.QueueLength.IsDriftedBM`) and $X_0$ is a random vector independent of the whole process $\xi$. Let $\mathcal F_s=\mathcal F(X(r);0\le r\le s)$ be the (uncompleted) natural filtration of $X$. Then for every $s\ge0$ the future-increment process
--
--   $$u\mapsto \xi(s+\max(u,0))-\xi(s)$$
--
--   (as a random element of the path space with its product $\sigma$-algebra) is independent of $\mathcal F_s$.
--
--   This is the independence of the post-$s$ increments of $X$ from $\mathcal F_s$ invoked in the proof of Corollary 1(c).
-- source:
--   Harrison & Reiman, Reflected Brownian Motion on an Orthant, Ann. Probab. 9(2) (1981) 302-308, https://doi.org/10.1214/aop/1176994471, p. 305, proof of Corollary 1

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process

namespace HarrisonReimanRBM.Orthant

open MeasureTheory ProbabilityTheory Reiman84.QueueLength

theorem future_indep_naturalFiltration {K : ℕ} (b : Fin K → ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X₀ : Ω → Fin K → ℝ) (ξ X : Ω → ℝ → Fin K → ℝ) (hX₀ : Measurable X₀)
    (hξ : IsDriftedBM b A P ξ) (hind : IndepFun X₀ ξ P) (hX : ∀ ω t, X ω t = X₀ ω + ξ ω t)
    (s : ℝ) (hs : 0 ≤ s) :
    Indep (naturalFiltration X s)
      (MeasurableSpace.comap (fun ω u => ξ ω (s + max u 0) - ξ ω s) inferInstance) P := by sorry

end HarrisonReimanRBM.Orthant
