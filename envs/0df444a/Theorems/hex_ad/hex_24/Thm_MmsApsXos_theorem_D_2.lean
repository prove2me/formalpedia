-- Prove2me | Theorems.hex_ad.hex_24.Thm_MmsApsXos_theorem_D_2
-- name    : MmsApsXos.theorem_D_2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:18.181904+00:00
-- url     : https://prove2.me/theorems/ad245724-e051-5818-8263-129c11ea9a01
-- title:
--   Simplified condition (5) for γ_{n*}^{n0}(1−δ,ε) ≥ ρ* + ε
-- statement:
--   Let $3/11\le\alpha<1/3$, $\varepsilon>0$, $\alpha\le\rho^*<1-\varepsilon$ and $0<\delta\le1-(\alpha+\varepsilon)$. There is a constant $C$ such that for all $n^*,n_0\ge1$: if
--   $$\tfrac{3(3\alpha-\rho^*-\alpha\ln(3\alpha)+\alpha\ln\rho^*)}{4\alpha}+\tfrac{1-3\alpha+(12\alpha-3)\ln(3\alpha)}{2(1-3\alpha)}\ge\tfrac{n_0}{n^*}+\varepsilon\Bigl(\tfrac5{4\alpha}+\tfrac{1-\ln(3\alpha)}{2(1-3\alpha)}\Bigr)+2\delta+\tfrac C{\sqrt{n^*}},$$
--   then the process of Definition F.1 satisfies $\gamma^{n_0}_{n^*}(1-\delta,\varepsilon)\ge\rho^*+\varepsilon$.
--
--   Differences from the source:
--   - reading: O(1/√n*) in (5) → an explicit constant C (depending on α, ε, ρ*, δ only) with C/√n* in its place; reason: the O-term has no stated constant; (5) is Corollary F.1 with d = Θ(√n*), whose remaining terms are O(1/√n*) uniformly in n*, n0
--   - reading: take integer d such that d ≤ n → d dropped; reason: d does not occur in (5), and 'n' is not a quantity of the statement (n* is)
--   - encoding: n*, n0 → n* ≥ 1, n0 ≥ 1; reason: (5) divides by n*; iterations are numbered from 1
--   - reading: α unrestricted in the statement → 3/11 ≤ α < 1/3; reason: Theorem D.2 restates Corollary F.1, whose process is Definition F.1 (p. 68, 3/11 ≤ α < 1/3); (5) contains ln(3α) and 1/(1 − 3α)
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem D.2, p. 60

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem D.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem D.2
(Corollary F.1 restated), p. 60). For `ε > 0` let `α ≤ ρ* < 1 − ε` and `0 < δ ≤ 1 − (α + ε)`.
Then `γ^{n0}_{n*}(1 − δ, ε) ≥ ρ* + ε` whenever
`3(3α − ρ* − α ln(3α) + α ln ρ*)/(4α) + (1 − 3α + (12α−3) ln(3α))/(2(1−3α))
 ≥ n0/n* + ε(5/(4α) + (1 − ln(3α))/(2(1−3α))) + 2δ + O(1/√n*)` (5).

**Formalization Note.** Reading of `O(1/√n*)`: there is a constant `C` (depending on
`α, ε, ρ*, δ`, not on `n*, n0`) such that (5) with `C/√n*` in place of `O(1/√n*)` implies the
conclusion for every `n* ≥ 1` and `n0 ≥ 1`; this is how (5) arises from Corollary F.1 with
`d = Θ(√n*)`. The printed integer `d ≤ n` does not occur in (5) and is dropped. The process is
Definition F.1 (`3/11 ≤ α < 1/3`), `gammaF α n* (1 − δ) ε n0`. -/
theorem theorem_D_2 (α : ℝ) (hα : 3 / 11 ≤ α) (hα' : α < 1 / 3) (ε : ℝ) (hε : 0 < ε)
    (ρs : ℝ) (hρs : α ≤ ρs) (hρs' : ρs < 1 - ε) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 - (α + ε)) :
    ∃ C : ℝ, ∀ nstar n0 : ℕ, 1 ≤ nstar → 1 ≤ n0 →
      (n0 : ℝ) / nstar + ε * (5 / (4 * α) + (1 - Real.log (3 * α)) / (2 * (1 - 3 * α))) +
          2 * δ + C / Real.sqrt nstar ≤
        3 * (3 * α - ρs - α * Real.log (3 * α) + α * Real.log ρs) / (4 * α) +
          (1 - 3 * α + (12 * α - 3) * Real.log (3 * α)) / (2 * (1 - 3 * α)) →
      ρs + ε ≤ gammaF α nstar (1 - δ) ε n0 := by sorry

end MmsApsXos
