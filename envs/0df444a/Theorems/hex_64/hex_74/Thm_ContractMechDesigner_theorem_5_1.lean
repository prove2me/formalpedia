-- Prove2me | Theorems.hex_64.hex_74.Thm_ContractMechDesigner_theorem_5_1
-- name    : ContractMechDesigner.theorem_5_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:05.766564+00:00
-- url     : https://prove2.me/theorems/647476ce-1299-555f-8eef-f420f6afd36d
-- title:
--   Theorem 5.1 (corrected: $\Pr[w_{\max}\ge z]$, scalar price) — anonymous pricing: a linear contract is optimal, $U_{\mathrm{posted}}=\max_z\phi^{(n)}(z)\Pr[w_{\max}\ge z]$
-- statement:
--   For an instance with $n\ge1$ agents, identical reward profiles $\gamma$ and identical contribution law $F$ (Assumption 2.3), with the intermediary restricted to anonymous pricing: some linear contract $\alpha\in[0,1]$ is optimal and attains $U_{\mathrm{posted}}$, and
--   $$U_{\mathrm{posted}}=\max_{z\in\mathrm{supp}F}\phi^{(n)}(z)\Pr[w_{\max}\ge z],$$
--   where $\phi^{(n)}$ is the virtual value of $F^n$.
--
--   Differences from the source:
--   - correction: $\phi^{(n)}(z)(1-F^n(z))$ → $\phi^{(n)}(z)\Pr[w_{\max}\ge z]$; reason: with an atom at $\bar w$ (truncated equal-revenue $F$, $n=1$) the printed program has value $0$ while posting the top price under $(1-\alpha)r=\bar w$ earns $R^*>0$ (`DISPROOF.md` §3); they agree off the atom
--   - correction: Definition 5.2: 'Post a price $p\in\mathbb R^m_+$' → a scalar price $p\ge0$; reason: the price is compared with scalar costs $c_i\le p$ and paid as $p\cdot x^\dagger_i$ (pp. 20–21)
--   - reading: intermediary's optimal anonymous price $\langle t,\gamma\rangle-\theta^{(n)}_t$ → any optimal price $p\ge0$, ties among optimal prices resolved in the principal's favour (`postedUtility`); reason: the page does not settle ties; with the right-endpoint atom the largest-reserve choice leaves $U_{\mathrm{posted}}$ unattained; this is the convention of $M^\star_t$, which allocates at zero virtual value
--   - encoding: $z\in\mathrm{supp}(F)$ → $z\in$ `vvDomain` (support points where $\phi$ is a real number); reason: the only excluded support point is the bottom of the support when the density vanishes there, where $\phi=-\infty$; it never attains the maximum
--   - encoding: 'there exists an optimal contract that is linear' and $\max$ → an optimal $\alpha\in[0,1]$ attaining `postedPayoff`, and `IsGreatest` of the program values; reason: same content
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 5.1, p. 21 (PDF 22); proof §C.6, p. 48 (PDF 49)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 5.1, p. 21 (PDF 22); proof in §C.6, p. 48 (PDF 49): under Assumption 5.1
(identical reward profiles `γ` and contribution law `F`, the intermediary restricted to anonymous
pricing) some linear contract is optimal, and the principal's optimal payoff is
`U_posted = max_{z ∈ supp F} ϕ^{(n)}(z)·Pr[w_max ≥ z]`.

**Formalization Note.** `ϕ^{(n)}` is the virtual value of `F^n` (`maxLaw μ n`), a real number on
`vvDomain (maxLaw μ n)`. The page's `1 − F^n(z)` is read as `Pr[w_max ≥ z]` (they differ only at the
right-endpoint atom, where the printed program undervalues the top price; see `DISPROOF.md`). The
intermediary posts a scalar price `p ≥ 0` maximizing her utility; among optimal prices the one best
for the principal is used (`postedUtility`). -/
theorem theorem_5_1 {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hn : 0 < n) (hμ : Assumption23 μ) (hγ : ∀ i, gamma I i = γ)
    (hF : ∀ i, contribLaw I i = μ) :
    (∃ α ∈ Icc (0 : ℝ) 1,
      (∀ t : Fin m → ℝ, IsContract t → postedUtility I t ≤ postedUtility I (linearContract m α)) ∧
      postedPayoff I = postedUtility I (linearContract m α)) ∧
    IsGreatest
      ((fun z => virtualValue (maxLaw μ n) z * survival (maxLaw μ n) z) '' vvDomain (maxLaw μ n))
      (postedPayoff I) := by sorry

end ContractMechDesigner
