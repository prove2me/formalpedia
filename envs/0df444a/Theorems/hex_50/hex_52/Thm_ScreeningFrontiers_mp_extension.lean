-- Prove2me | Theorems.hex_50.hex_52.Thm_ScreeningFrontiers_mp_extension
-- name    : ScreeningFrontiers.mp_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:23.795483+00:00
-- url     : https://prove2.me/theorems/50522f79-e26c-5d44-8384-339ae5837b18
-- title:
--   Extending a finite-type mechanism to all types by discounted menu pricing
-- statement:
--   Let $\mu$ be a type distribution on a compact $T \subseteq \mathbb R$ and $\lambda \ge 0$ continuous on $T$. Let $(y_i, q_i)_{i<n}$ be a finite mechanism on representative types $r_i \in T$. Assume it is IC and IR at the representatives, with $|q_i| \le K$ and indirect utilities $U_i = v(y_i, r_i) - q_i \in [0, K]$, and that each $v(y_i, \cdot)$ is continuous on $T$.
--
--   Let $\kappa$ be a measurable cell assignment with $\kappa(t) < n$ on $T$. Assume that for every $t \in T$:
--
--   1. $|v(y_j, t) - v(y_j, r_{\kappa(t)})| \le \omega$ for all $j$;
--   2. the finite weights satisfy $\lambda'_{\kappa(t)} \le \lambda(t) + \omega_\lambda$, with $\omega_\lambda \ge 0$.
--
--   Fix $\eta \in (0,1]$. Offer the menu $\{(y_j, (1-\eta) q_j - \omega - \eta K)\}$ to every type in $T$ and let each type choose a best item. The resulting mechanism is measurable, IC and IR on $T$, uses only the allocations $y_j$, and satisfies
--   $$\text{Objective} \;\ge\; \sum_{i<n} \mu\{\kappa = i\}\bigl(\lambda'_i U_i + q_i\bigr) - \bigl(\omega_\lambda K + 2\eta K + \omega + 2\omega/\eta\bigr).$$
--
--   The price discount makes nearby types switch only to items whose price is close to or above their representative's. This is the robustness idea of Madarász and Prat (2017) used in Lemma 7.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 7 (Madarász and Prat 2017; Carroll 2017), p. 59, and its use in the proof of Lemma 6, pp. 58–60

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Extension of a finite-type mechanism to all types** (in the spirit of Madarász and Prat 2017,
Lemma 7 of arXiv:2602.20087v2, p. 59). A finite IC and IR mechanism `(y i, q i)` on representative
types `r i ∈ T` (`i < n`) with `|q i| ≤ K` and indirect utilities in `[0, K]` is offered as a menu
to every type of `T`, at the discounted prices `(1 − η) q i − (ω + η K)`; each type picks a best
item. If every type `t ∈ T` lies in the cell of a representative `r (cell t)` at which all menu
values `v (y j)` differ from their values at `t` by at most `ω`, and the finite welfare weights
satisfy `lw (cell t) ≤ lam t + ωl`, the resulting mechanism is measurable, IC and IR on `T`, uses
only the menu allocations, and its objective is at least the cell-weighted finite objective minus
`ωl K + 2ηK + ω + 2ω/η`. -/
theorem mp_extension {α : Type*} [MeasurableSpace α]
    (T : Set ℝ) (hT : IsCompact T) (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : ContinuousOn lam T) (hlam0 : ∀ t ∈ T, 0 ≤ lam t)
    (v : α → ℝ → ℝ) (n : ℕ) (hn : 0 < n) (r : ℕ → ℝ) (y : ℕ → α) (q lw : ℕ → ℝ)
    (hr : ∀ i < n, r i ∈ T) (hcont : ∀ i < n, ContinuousOn (v (y i)) T)
    (hIC : ∀ i < n, ∀ j < n, v (y j) (r i) - q j ≤ v (y i) (r i) - q i)
    (hIR : ∀ i < n, 0 ≤ v (y i) (r i) - q i)
    (K : ℝ) (hq : ∀ i < n, |q i| ≤ K) (hU : ∀ i < n, v (y i) (r i) - q i ≤ K)
    (cell : ℝ → ℕ) (hcell : Measurable cell) (hcellT : ∀ t ∈ T, cell t < n)
    (ω ωl η : ℝ) (hωl0 : 0 ≤ ωl) (hη : 0 < η) (hη1 : η ≤ 1)
    (hω : ∀ t ∈ T, ∀ j < n, |v (y j) t - v (y j) (r (cell t))| ≤ ω)
    (hωl : ∀ t ∈ T, lw (cell t) ≤ lam t + ωl) :
    ∃ m : Mech α, Regular v μ m ∧ RangeIn T (y '' Iio n) m ∧ IC v T m ∧ IR v T m ∧
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * (lw i * (v (y i) (r i) - q i) + q i)
        - (ωl * K + 2 * η * K + ω + 2 * ω / η) ≤ objective v μ lam m := by sorry

end ScreeningFrontiers
