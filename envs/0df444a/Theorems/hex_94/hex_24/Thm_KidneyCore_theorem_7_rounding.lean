-- Prove2me | Theorems.hex_94.hex_24.Thm_KidneyCore_theorem_7_rounding
-- name    : KidneyCore.theorem_7_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:16:36.128243+00:00
-- url     : https://prove2.me/theorems/9424e3e6-7911-5519-9d74-65de7112e2d2
-- title:
--   Simultaneous logarithmic rounding for every fixed cycle bound $\Delta$
-- statement:
--   Fix the number of groups $g$, the minimum positive arc probability $p\in(0,1]$ and a cycle bound $\Delta\ge2$. There is a constant $C_0=C_0(g,p,\Delta)>0$ with the following property. In the finite-group random compatibility model with these parameters, let $m:=|V|$. With probability at least $1-(m+2)^{-4}$ over the compatibility arcs, the following holds **simultaneously for every** fractional exchange $y$ using cycles of length at most $\Delta$: there is an integral exchange $E$ of the original graph such that
--
--   $$\sum_{i\in N}\Big(\Big\lfloor \sum_{c\in\mathcal C_\Delta}\gamma^i_c\,y_c\Big\rfloor-u_i(E)\Big)^+\ \le\ C_0\log(m+2).$$
--
--   This is the general-$\Delta$ analogue of Lemma 5 established in Appendix C.2: cycles of $y$ are aggregated by augmented pattern, aggregate weights are rounded down, and on a strengthened uniform event $R_h$ with $h=\lceil K_\Delta\log(m+2)\rceil$ the retained pattern copies are realized by vertex-disjoint cycles, losing at most $\Delta P_\Delta+\Delta(\Delta-1)P_\Delta h$ units. Uniformity over $y$ matters because the fractional exchange of Lemma 2 depends on the realized graph.
--
--   **Formalization Note** The event is stated inside the realized economy `M.economyAt ω`; floors are `y.utilityFloor`, the deficit is `aggregateDeficit`, and the tail is `fourthPowerTail`.
-- source:
--   Gergely Csáji and Thành Nguyen, Core-Stable Kidney Exchange via Altruistic Donors, arXiv:2602.10725v2, Appendix C.2, proof of Theorem 7, pp. 46–47 (aggregate-pattern rounding, the strengthened event R_h, and the bound d(G) ≤ ΔP_Δ + Δ(Δ−1)P_Δ h on R_h with Pr(R_h) ≥ 1−(m+2)^{−4}).

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

theorem theorem_7_rounding :
    ∀ (g : ℕ) (p : ℝ) (Δ : ℕ), 0 < g → 0 < p → p ≤ 1 → 2 ≤ Δ →
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω),
          M.HasParameters g p Δ →
          M.μ {ω | ∀ y : FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
            ∃ X : Exchange (M.economyAt ω).graph,
              (aggregateDeficit (M.economyAt ω)
                (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
                  logarithmicBound C₀ (Nat.card V)} ≥
            1 - fourthPowerTail (Nat.card V) := by sorry

end KidneyCore
