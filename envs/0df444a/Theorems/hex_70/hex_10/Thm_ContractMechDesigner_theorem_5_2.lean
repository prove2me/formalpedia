-- Prove2me | Theorems.hex_70.hex_10.Thm_ContractMechDesigner_theorem_5_2
-- name    : ContractMechDesigner.theorem_5_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:20.576569+00:00
-- url     : https://prove2.me/theorems/7010282f-6af8-5cc2-a86c-ff0c144c5f0a
-- title:
--   Theorem 5.2 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$, scalar price) — anonymous pricing: tight PoDM $\Theta(\log\kappa)$, PoA $\Theta((\log\kappa)^2)$ (regular)
-- statement:
--   As Theorem 4.1 with the intermediary restricted to anonymous pricing (Assumption 5.1: identical reward profiles $\gamma$, $r=\sum_j\gamma_j$, identical law $F$) and $U_{\mathrm{posted}}$ in place of $U^*$: an absolute $C>0$ with $U_{\mathrm{sb}}\le C(1+\log\kappa)U_{\mathrm{posted}}$ and $U_{\mathrm{fb}}\le C(1+\log\kappa)^2U_{\mathrm{posted}}$ for every admissible regular $F$ with $\mathrm{supp}(F)=[\underline w,\bar w]$, $0<\underline w\le\bar w\le r$, $\bar w\le\kappa\underline w$, and every $n\ge1$; and absolute $c>0$, $\kappa_0\ge1$ such that for every $\kappa\ge\kappa_0$ some such instance has $U_{\mathrm{sb}}\ge c\log\kappa\cdot U_{\mathrm{posted}}$ and $U_{\mathrm{fb}}\ge c(\log\kappa)^2U_{\mathrm{posted}}$.
--
--   Differences from the source:
--   - reading: 'tight' (footnote 15) → an upper bound for every admissible instance and every $n$, plus an attainment/approach clause; reason: footnote 15 defines tightness this way
--   - reading: $\Theta_\kappa(\log\kappa)$, $\Theta_\kappa((\log\kappa)^2)$ → absolute $C$ with bounds $C(1+\log\kappa)$, $C(1+\log\kappa)^2$; absolute $c,\kappa_0$ with lower bounds $c\log\kappa$, $c(\log\kappa)^2$ for $\kappa\ge\kappa_0$; reason: $\log\kappa=0$ at $\kappa=1$ while PoDM $\ge1$; the proof's bound $64\eta$ for $\bar w/\underline w\le4$ (p. 40) supports $1+\log\kappa$
--   - encoding: ratio bound PoDM $=U_{\mathrm{sb}}/U_{\mathrm{posted}}$, PoA $=U_{\mathrm{fb}}/U_{\mathrm{posted}}$ (footnote 16) → multiplicative inequality between the benchmark and the payoff; reason: $x/0=0$ in Lean; the multiplicative form is the ratio bound whenever the payoff is positive, which it is under Assumption 2.3
--   - encoding: $\bar w/\underline w\le\kappa$ → $\bar w\le\kappa\,\underline w$; reason: same condition for $\underline w>0$, no division
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - correction: Definition 5.2: 'Post a price $p\in\mathbb R^m_+$' → a scalar price $p\ge0$; reason: the price is compared with scalar costs $c_i\le p$ and paid as $p\cdot x^\dagger_i$ (pp. 20–21)
--   - reading: intermediary's optimal anonymous price $\langle t,\gamma\rangle-\theta^{(n)}_t$ → any optimal price $p\ge0$, ties among optimal prices resolved in the principal's favour (`postedUtility`); reason: the page does not settle ties; with the right-endpoint atom the largest-reserve choice leaves $U_{\mathrm{posted}}$ unattained; this is the convention of $M^\star_t$, which allocates at zero virtual value
--   - generalization: tightness of PoDM and tightness of PoA, two separate claims → one instance per $\kappa$ witnessing both lower bounds; reason: Example C.2 (pp. 36, 49) witnesses both at once, as for Theorem 4.1 (p. 41); the joint clause implies each printed lower bound
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 5.2, p. 22 (PDF 23); proof §C.7, p. 49 (PDF 50)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 5.2, p. 22 (PDF 23); proof in §C.7, p. 49 (PDF 50): under Assumption 5.1, if
the contribution law `F` is regular with `supp(F) = [w, w̄]`, `0 < w ≤ w̄ ≤ r`, `1 ≤ w̄/w ≤ κ`, the
tight PoDM is `Θ_κ(log κ)` and the tight PoA is `Θ_κ((log κ)^2)`, where now
`PoDM = U_sb/U_posted`, `PoA = U_fb/U_posted` (footnote 16).

**Formalization Note.** As Theorem 4.1, with `U_posted` (`postedPayoff`) in place of `U*`, identical
reward profiles `γ` (Assumption 5.1) and `r = Σ_j γ_j`. -/
theorem theorem_5_2 :
    (∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (w wbar κ : ℝ) (μ : Measure ℝ)
        [IsProbabilityMeasure μ],
        0 < n → Assumption23 μ → (∀ i, gamma I i = γ) → (∀ i, contribLaw I i = μ) →
        μ.support = Icc w wbar → 0 < w → w ≤ wbar → wbar ≤ ∑ j, γ j → 1 ≤ κ → wbar ≤ κ * w →
        secondBest μ n ≤ C * (1 + Real.log κ) * postedPayoff I ∧
          firstBest μ n ≤ C * (1 + Real.log κ) ^ 2 * postedPayoff I) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ (n m : ℕ) (I : Instance n m) (γ : Fin m → ℝ) (w wbar : ℝ) (μ : Measure ℝ)
        (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ (∀ i, gamma I i = γ) ∧ (∀ i, contribLaw I i = μ) ∧
        μ.support = Icc w wbar ∧ 0 < w ∧ w ≤ wbar ∧ wbar ≤ ∑ j, γ j ∧ wbar ≤ κ * w ∧
        c * Real.log κ * postedPayoff I ≤ secondBest μ n ∧
        c * Real.log κ ^ 2 * postedPayoff I ≤ firstBest μ n) := by sorry

end ContractMechDesigner
