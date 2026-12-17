-- Prove2me | Theorems.hex_4c.hex_e2.Thm_ContractMechDesigner_theorem_4_1
-- name    : ContractMechDesigner.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:04.415383+00:00
-- url     : https://prove2.me/theorems/4ce25949-db21-5cfa-bb04-08ffe33d1523
-- title:
--   Theorem 4.1 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$) — tight PoDM $\Theta(\log\kappa)$ and PoA $\Theta((\log\kappa)^2)$ for regular contributions
-- statement:
--   There is an absolute constant $C>0$ such that for every $n\ge1$, every instance whose agents share the expected reward $r$ and a contribution law $F$ satisfying Assumption 2.3 with $\mathrm{supp}(F)=[\underline w,\bar w]$, $0<\underline w\le\bar w\le r$, and every $\kappa\ge1$ with $\bar w\le\kappa\underline w$:
--   $U_{\mathrm{sb}}\le C(1+\log\kappa)\,U^*$ and $U_{\mathrm{fb}}\le C(1+\log\kappa)^2\,U^*$.
--   Conversely there are absolute $c>0$ and $\kappa_0\ge1$ such that for every $\kappa\ge\kappa_0$ some such instance with $\bar w\le\kappa\underline w$ has $U_{\mathrm{sb}}\ge c\log\kappa\cdot U^*$ and $U_{\mathrm{fb}}\ge c(\log\kappa)^2\cdot U^*$.
--
--   Differences from the source:
--   - reading: 'tight' (footnote 15) → an upper bound for every admissible instance and every $n$, plus an attainment/approach clause; reason: footnote 15 defines tightness this way
--   - reading: $\Theta_\kappa(\log\kappa)$, $\Theta_\kappa((\log\kappa)^2)$ → absolute $C$ with bounds $C(1+\log\kappa)$, $C(1+\log\kappa)^2$; absolute $c,\kappa_0$ with lower bounds $c\log\kappa$, $c(\log\kappa)^2$ for $\kappa\ge\kappa_0$; reason: $\log\kappa=0$ at $\kappa=1$ while PoDM $\ge1$; the proof's bound $64\eta$ for $\bar w/\underline w\le4$ (p. 40) supports $1+\log\kappa$
--   - encoding: ratio bound PoDM $=U_{\mathrm{sb}}/U^*$, PoA $=U_{\mathrm{fb}}/U^*$ → multiplicative inequality between the benchmark and the payoff; reason: $x/0=0$ in Lean; the multiplicative form is the ratio bound whenever the payoff is positive, which it is under Assumption 2.3
--   - encoding: $\bar w/\underline w\le\kappa$ → $\bar w\le\kappa\,\underline w$; reason: same condition for $\underline w>0$, no division
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - encoding: $U^*=\max_t U(t)$ → `optimalPayoff` = supremum of $U(t)$ over $t\in\mathbb R^m_+$; reason: the supremum is the maximum when attained (Theorem 3.1); no instance changes
--   - generalization: tightness of PoDM and tightness of PoA, two separate claims → one instance per $\kappa$ witnessing both lower bounds; reason: Example C.2 (p. 36) witnesses both at once (p. 41); the joint clause implies each printed lower bound
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.1, p. 18 (PDF 19); proof §C.3, pp. 36–41 (PDF 37–42)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 4.1, p. 18 (PDF 19); proof in §C.3, pp. 36–41 (PDF 37–42): for agents with
identical expected rewards `r` and regular contribution law `F` with `supp(F) = [w, w̄]`,
`0 < w ≤ w̄ ≤ r`, `1 ≤ w̄/w ≤ κ`, the tight PoDM is `Θ_κ(log κ)` and the tight PoA is
`Θ_κ((log κ)^2)`.

**Formalization Note.** "Tight" (footnote 15): an upper bound valid for every such `F` and every
`n`, and an instance attaining the order. The ratios are stated multiplicatively
(`U_sb ≤ C (1 + log κ) U*`, `U_fb ≤ C (1 + log κ)^2 U*`) with an absolute constant `C` chosen before
everything else; `1 + log κ` replaces `log κ`, which vanishes at `κ = 1` where PoDM ≥ 1 (the proof's
bound `64η` for `w̄/w ≤ 4`, p. 40). The lower bound: an absolute `c > 0` and `κ₀` such that for every
`κ ≥ κ₀` some admissible instance with `w̄ ≤ κ w` has `U_sb ≥ c log κ · U*` and
`U_fb ≥ c (log κ)^2 · U*` (Example C.2). `w̄/w ≤ κ` is written `w̄ ≤ κ w`. Agents share `r` and `F`
(Assumption 4.4); `U*` is the optimal payoff over all contracts. -/
theorem theorem_4_1 :
    (∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} (I : Instance n m) (r w wbar κ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        0 < n → Assumption23 μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
        μ.support = Icc w wbar → 0 < w → w ≤ wbar → wbar ≤ r → 1 ≤ κ → wbar ≤ κ * w →
        secondBest μ n ≤ C * (1 + Real.log κ) * optimalPayoff I ∧
          firstBest μ n ≤ C * (1 + Real.log κ) ^ 2 * optimalPayoff I) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ (n m : ℕ) (I : Instance n m) (r w wbar : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        μ.support = Icc w wbar ∧ 0 < w ∧ w ≤ wbar ∧ wbar ≤ r ∧ wbar ≤ κ * w ∧
        c * Real.log κ * optimalPayoff I ≤ secondBest μ n ∧
        c * Real.log κ ^ 2 * optimalPayoff I ≤ firstBest μ n) := by sorry

end ContractMechDesigner
