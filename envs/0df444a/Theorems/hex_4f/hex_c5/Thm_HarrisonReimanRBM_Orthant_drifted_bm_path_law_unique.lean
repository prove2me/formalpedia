-- Prove2me | Theorems.hex_4f.hex_c5.Thm_HarrisonReimanRBM_Orthant_drifted_bm_path_law_unique
-- name    : HarrisonReimanRBM.Orthant.drifted_bm_path_law_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:01.513123+00:00
-- url     : https://prove2.me/theorems/4fc55942-6f32-5181-a3d8-bd6e59989b11
-- title:
--   Path law of a drifted Brownian motion is unique
-- statement:
--   Let $\xi$ on $(\Omega,\mathcal F,P)$ and $\xi'$ on $(\Omega',\mathcal F',P')$ be two $K$-dimensional Brownian motions started at $0$ with the same drift vector $b$ and covariance matrix $A$ (`Reiman84.QueueLength.IsDriftedBM`). Consider the paths restricted to $[0,\infty)$, extended constantly to negative times: $\bar\xi(u)=\xi(\max(u,0))$. Then $\bar\xi$ and $\bar\xi'$ have the same law as random elements of the path space $(\mathbb R^K)^{\mathbb R}$ with its product $\sigma$-algebra:
--
--   $$P\circ\bar\xi^{-1}=P'\circ\bar\xi'^{-1}.$$
--
--   In other words, the law of a Brownian motion with drift $b$ and covariance $A$ on $[0,\infty)$ is determined by $(b,A)$. This is what makes the transition kernel in Corollary 1(c) depend only on $(Q,A,b)$ and not on the underlying probability space.
-- source:
--   Harrison & Reiman, Reflected Brownian Motion on an Orthant, Ann. Probab. 9(2) (1981) 302-308, https://doi.org/10.1214/aop/1176994471, p. 305, proof of Corollary 1

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process

namespace HarrisonReimanRBM.Orthant

open MeasureTheory ProbabilityTheory Reiman84.QueueLength

theorem drifted_bm_path_law_unique {K : ℕ} (b : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → ℝ → Fin K → ℝ)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (ξ' : Ω' → ℝ → Fin K → ℝ)
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ') :
    P.map (fun ω u => ξ ω (max u 0)) = P'.map (fun ω u => ξ' ω (max u 0)) := by sorry

end HarrisonReimanRBM.Orthant
