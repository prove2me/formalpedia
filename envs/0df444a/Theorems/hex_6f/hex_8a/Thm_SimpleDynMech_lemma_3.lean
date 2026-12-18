-- Prove2me | Theorems.hex_6f.hex_8a.Thm_SimpleDynMech_lemma_3
-- name    : SimpleDynMech.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:51:30.677589+00:00
-- url     : https://prove2.me/theorems/6f8a4b97-9405-5dc3-8d3e-7c8c8a6dda18
-- title:
--   Lemma 3 — monotone allocations lose no revenue, and every monotone allocation is implementable
-- statement:
--   Fix a multi-period market (weakly decreasing $\delta_t\in(0,1]$). (i) For every anonymous mechanism $M$ — by the revelation principle, an incentive-compatible direct mechanism satisfying voluntary participation, with a.e.-measurable $r_t,p_t$ so that its revenue is defined — there is an anonymous, incentive-compatible mechanism $\bar M$ (again with voluntary participation and a.e.-measurable) whose allocation functions $\bar r_1,\dots,\bar r_T$ are non-decreasing on $[0,1]$, with $\mathrm{rev}(\bar M)\ge\mathrm{rev}(M)$ and selling no more of the good than $M$. (ii) Conversely, for any functions $r_1,\dots,r_T:[0,1]\to[0,1]$ that are non-decreasing, there is an anonymous, incentive-compatible mechanism with voluntary participation (payments in $[0,1]$, a.e.-measurable) whose allocation functions are $r_1,\dots,r_T$.
--
--   Differences from the source:
--   - encoding: periods t ∈ {1,…,T}, U_{T+1} ≡ 0 → periods t ∈ {0,…,T−1} (ℕ, t < T), utility M T ≡ 0; reason: Lean index base; a shift by one, same instances
--   - reading: for every anonymous mechanism M → for every direct mechanism M with IsAEMeasurableMech, IsIC and IsVP; reason: the proof (p. 14) reduces to incentive-compatible M by the revelation principle; (VP) is the paper's standing convention (p. 10); measurability makes rev(M) defined
--   - generalization: M̄ achieves as much revenue as M → revenue M ≤ revenue Mbar and in addition sold Mbar ≤ sold M; reason: the proof of Theorem 1 needs M̄ to respect the inventory; the construction (r̄ = r if δ strictly decreasing; Section 4 serves every buyer of the region I at once, who is served for sure under M) sells the same mass; dropping the extra clause gives the source claim
--   - generalization: an anonymous and incentive-compatible mechanism with allocation r_1,…,r_T → a mechanism with IsAEMeasurableMech, IsIC, IsVP and payments in [0,1], whose allocation equals r_t on [0,1]; reason: the payment formula of p. 15 gives p_t(0) = 0 and 0 ≤ p_t ≤ 1, and it is measurable; the extra conclusions specialize to the source claim
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Lemma 3, p. 13

import Mathlib
import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue

namespace SimpleDynMech

open Set

/-- **Lemma 3** (Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms,
arXiv:2410.11738v1, Lemma 3, p. 13; weakly decreasing discount factors: Section 4, pp. 18–21).
For every anonymous mechanism `M` there exists a collection of monotone non-decreasing functions
`r̄_1, …, r̄_T` corresponding to an anonymous, incentive-compatible mechanism `M̄` that achieves as
much revenue as `M`. Conversely, given non-decreasing functions `r_1, …, r_T`, there is an
anonymous and incentive-compatible mechanism `M` for which these functions describe the
allocation.

**Formalization Note.**
* "Every anonymous mechanism" is read through the revelation principle (proof, p. 14): `M` is a
  direct mechanism satisfying (IC) and (VP); it is a.e.-measurable so that its revenue is
  defined. `M̄` is again a.e.-measurable, (IC) and (VP), with `r̄_t` non-decreasing on `[0,1]`.
* `δ` is only weakly decreasing (the market's standing assumption; Section 4).
* Added conclusion: `M̄` sells no more than `M` (`sold M̄ ≤ sold M`); the construction of
  Section 4 serves every buyer eventually served by `M`, at the same or an earlier period, and
  the proof of Theorem 1 needs `M̄` to respect the inventory.
* Converse: for every family of `r_t : [0,1] → [0,1]` non-decreasing on `[0,1]` (`t < T`) there is
  an (IC), (VP) mechanism with allocation `r_t` on `[0,1]`, with payments in `[0,1]` (the model's
  `p_t : [0,1] → [0,1]`, p. 10) and, in addition, a.e.-measurable. -/
theorem lemma_3 (m : Market) :
    (∀ M : Mechanism m, IsAEMeasurableMech M → IsIC M → IsVP M →
      ∃ Mbar : Mechanism m, IsAEMeasurableMech Mbar ∧ IsIC Mbar ∧ IsVP Mbar ∧
        (∀ t < m.T, MonotoneOn (Mbar.r t) (Icc (0 : ℝ) 1)) ∧
        revenue M ≤ revenue Mbar ∧ sold Mbar ≤ sold M) ∧
    (∀ r : ℕ → ℝ → ℝ,
      (∀ t < m.T, MonotoneOn (r t) (Icc (0 : ℝ) 1) ∧ MapsTo (r t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) →
      ∃ M : Mechanism m, IsAEMeasurableMech M ∧ IsIC M ∧ IsVP M ∧
        ∀ t < m.T, ∀ v ∈ Icc (0 : ℝ) 1, M.r t v = r t v) := by sorry

end SimpleDynMech
