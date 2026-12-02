-- Prove2me | Theorems.hex_6a.hex_eb.Thm_RankBasedSDI_LoadBalancing_yamada_watanabe_SDIR
-- name    : RankBasedSDI.LoadBalancing.yamada_watanabe_SDIR
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:15.841574+00:00
-- url     : https://prove2.me/theorems/6aeb2341-e827-5776-b1c9-a736a726f050
-- title:
--   Yamada–Watanabe: pathwise uniqueness gives uniqueness in law for (SDIR)
-- statement:
--   **Yamada–Watanabe: pathwise uniqueness implies uniqueness in law for (SDIR).**
--
--   Fix data $b,m,\sigma\in\mathbb R^N$ and assume pathwise uniqueness holds for the rank-based stochastic differential inclusion with reflection (SDIR) with these data: any two weak solutions $(X,L,B,\beta)$ and $(X',L',B,\beta')$ on a common filtered probability space, driven by the same Brownian motion $B$ and with $X(0)=X'(0)$ a.s., satisfy $X=X'$ and $L=L'$ on $[0,\infty)$ a.s.
--
--   Let $(X_1,L_1,B_1,\beta_1)$ on $(\Omega_1,\mathcal F_1,(\mathcal F^1_t),P_1)$ and $(X_2,L_2,B_2,\beta_2)$ on $(\Omega_2,\mathcal F_2,(\mathcal F^2_t),P_2)$ be two weak solutions of (SDIR) with the same data, and suppose the initial laws agree:
--
--   $$
--   \operatorname{Law}_{P_1}(X_1(0))=\operatorname{Law}_{P_2}(X_2(0)).
--   $$
--
--   Then the triples have the same law as processes on $[0,\infty)$:
--
--   $$
--   \operatorname{Law}_{P_1}\big(X_1,L_1,B_1\big)=\operatorname{Law}_{P_2}\big(X_2,L_2,B_2\big).
--   $$
--
--   This is the uniqueness-in-law half of the Yamada–Watanabe theorem (Yamada–Watanabe 1971, Kurtz 2014), asserted for (SDIR) in the Yamada–Watanabe–Kurtz remark of §2 of Atar–Ichiba. Combined with Proposition 3.1 (pathwise uniqueness), it shows that all subsequential limits in Proposition 4.1(ii) have the same law, which is what makes the whole sequence converge in Proposition 4.1(iii).
--
--   **Formalization Note** Weak solutions are the mission's `IsWeakSolutionSDIR`, pathwise uniqueness is `PathwiseUniqueSDIR`. The three processes are packed into one $\mathbb R^{3N}$-valued process via `Fin.append`, and the law is compared on paths indexed by `ℝ≥0` (`IdentDistrib`). The drift $\beta$ is not part of the conclusion, since it is not unique.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §2, Remark "Yamada–Watanabe–Kurtz" (label rem: Yamada-Watanabe-Kurtz); Yamada–Watanabe, J. Math. Kyoto Univ. 11 (1971), Prop. 1; Kurtz, Electron. J. Probab. 19 (2014), Thm 3.14

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem yamada_watanabe_SDIR {N : ℕ} (b m σ : Fin N → ℝ) (hpu : PathwiseUniqueSDIR b m σ)
    {Ω₁ Ω₂ : Type} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (F₁ : Filtration ℝ≥0 mΩ₁) (F₂ : Filtration ℝ≥0 mΩ₂)
    (X₁ L₁ B₁ β₁ : Ω₁ → ℝ → Fin N → ℝ) (X₂ L₂ B₂ β₂ : Ω₂ → ℝ → Fin N → ℝ)
    (h₁ : IsWeakSolutionSDIR b m σ P₁ F₁ X₁ L₁ B₁ β₁)
    (h₂ : IsWeakSolutionSDIR b m σ P₂ F₂ X₂ L₂ B₂ β₂)
    (h0 : P₁.map (fun ω => X₁ ω 0) = P₂.map (fun ω => X₂ ω 0)) :
    IdentDistrib (fun ω (t : ℝ≥0) => Fin.append (Fin.append (X₁ ω t) (L₁ ω t)) (B₁ ω t))
      (fun ω (t : ℝ≥0) => Fin.append (Fin.append (X₂ ω t) (L₂ ω t)) (B₂ ω t)) P₁ P₂ := by sorry

end RankBasedSDI.LoadBalancing
