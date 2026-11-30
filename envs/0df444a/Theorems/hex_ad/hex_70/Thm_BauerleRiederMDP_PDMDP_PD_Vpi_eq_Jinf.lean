-- Prove2me | Theorems.hex_ad.hex_70.Thm_BauerleRiederMDP_PDMDP_PD_Vpi_eq_Jinf
-- name    : BauerleRiederMDP.PDMDP.PD.Vpi_eq_Jinf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:47:49.012526+00:00
-- url     : https://prove2.me/theorems/ad70f96c-0ffe-4272-8b35-2ccb607c9e55
-- title:
--   Theorem 8.2.1: $V_\pi = J_\infty(f_n)$ for Markov policies
-- statement:
--   Let a Piecewise Deterministic Markov Decision Model have an upper bounding function $b$ with $\alpha_b<1$ (for the embedded model with relaxed controls). For every Markov policy $\pi=(f_n)$, $f_n:E\to A$, and every initial state $x\in E$,
--   $$
--   V_\pi(x)=\mathbb E^\pi_x\Big[\int_0^\infty e^{-\beta t}\,r(X_t,\pi_t)\,dt\Big]=J_\infty(f_n)(x).
--   $$
--   Here the left side is computed from the law $\mathbb P^\pi_x$ of the marked point process $(T_n,Z_n)$ (exponential sojourns with rate $\lambda$, jump goals drawn from $Q$ at the state and action just before the jump), with $X_t=\varphi^{f_n(Z_n)}_{t-T_n}(Z_n)$ and $\pi_t=f_n(Z_n)(t-T_n)$ on $[T_n,T_{n+1})$. The right side is the total reward $\lim_n J_n(f_n)$ of the embedded discrete-time model with reward $r'(x,\alpha)=\int_0^\infty e^{-(\beta+\lambda)t}r(\varphi^\alpha_t(x),\alpha_t)\,dt$ and substochastic kernel $Q'(B\mid x,\alpha)=\lambda\int_0^\infty e^{-(\beta+\lambda)t}Q(B\mid\varphi^\alpha_t(x),\alpha_t)\,dt$.
--
--   This identity reduces the continuous-time control problem to a discrete-time Markov Decision Process; in particular $V_\infty=J_\infty$.
--
--   **Formalization Note** Both sides take values in `EReal`; integrals are the difference of the Lebesgue integrals of the positive and the negative part, and $J_\infty(f_n)$ is the `limsup` of $J_n(f_n)$, which is a limit here.
-- source:
--   Bäuerle & Rieder, Markov Decision Processes with Applications to Finance (2011), Theorem 8.2.1, p.248 (PDF 259); Bäuerle & Rieder, Optimal control of piecewise deterministic Markov processes with finite time horizon (2010), https://publikationen.bibliothek.kit.edu/1000032908, Theorem 1

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)

namespace BauerleRiederMDP.PDMDP.PD

theorem Vpi_eq_Jinf {E U : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U] (M : JumpModel E U) (b : E → ℝ)
    (hb : M.IsUpperBounding b) (hα : M.relaxedStage.alphaB b < 1)
    (π : ℕ → DecisionRule E U) (x : E) :
    M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x := by sorry

end BauerleRiederMDP.PDMDP.PD
