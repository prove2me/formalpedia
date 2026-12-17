-- Prove2me | Theorems.hex_c1.hex_af.Thm_ContractMechDesigner_theorem_3_1
-- name    : ContractMechDesigner.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:27.700858+00:00
-- url     : https://prove2.me/theorems/c1afc14c-3782-523f-88f4-b3698044cdaa
-- title:
--   Theorem 3.1 (corrected: winner probabilities, threshold factor, survival) — optimal contract characterization
-- statement:
--   For an admissible instance let $U(t)$ be the principal's payoff when the intermediary answers $t\in\mathbb R^m_+$ with $M^\star_t$.
--
--   (i) For every $t\in\mathbb R^m_+$, $U(t)=\sum_i\langle1-t,\gamma_i\rangle\cdot\Pr_{w_t\sim F_t}[i\text{ is the winner of the virtual welfare maximizer on }w_t]$, where $i$ wins iff $\phi_{t,i}(w_{t,i})\ge\max_j(\phi_{t,j}(w_{t,j}))^+$ with ties to the lowest index; so the optimal contracts and payoff are the maximizers and supremum of this program.
--
--   (ii) If $\gamma_i\equiv\gamma$ ($r=\sum_j\gamma_j$), some linear contract $\alpha\in[0,1]$ is optimal and attains $U^*$, and for every $\alpha\in[0,1]$
--   $$U(\alpha\mathbf 1)=\sum_i(1-\alpha)r\cdot\Pr_{w\sim F}\big[\phi_i(w_i)\ge(1-\alpha)r,\ \phi_i(w_i)=\max_j\phi_j(w_j),\ \phi_j(w_j)<\phi_i(w_i)\ \forall j<i\big].$$
--
--   (iii) If moreover $F_i\equiv F$ and $n\ge1$, some linear contract is optimal, $U^*=\max_{z\in\mathrm{supp}F}\phi(z)\Pr[w_{\max}\ge z]$, and every maximizer $z^\star$ equals $(1-\alpha^\star)r+\theta$ for an optimal linear contract $\alpha^\star\in[0,1]$ and a monopoly price $\theta$ of $F_{\alpha^\star}$.
--
--   Differences from the source:
--   - correction: (i) $\Pr[\phi_{t,i}(w_{t,i})\ge\max_j(\phi_{t,j}(w_{t,j}))^+]$ → the probability that $i$ is the winner (also strictly above every lower-indexed agent); reason: under the right-endpoint atom of Assumption 2.3 ties have positive probability and the printed sum counts a tied sale once per tied agent, so the program exceeds $U^*$ (two i.i.d. agents with an atom; `DISPROOF.md` §1)
--   - correction: (ii) $\sum_i\phi_i(z_{\alpha,i})\Pr[w_i\ge z_{\alpha,i}\wedge\phi_i(w_i)=\max_j\phi_j(w_j)]$ → $\sum_i(1-\alpha)r\Pr[\phi_i(w_i)\ge(1-\alpha)r,\ i\text{ the winner}]$; reason: step (c) of the proof (p. 35) needs $\phi_{\alpha,i}(\theta_{\alpha,i})=0$, false when $\theta_{\alpha,i}$ is the bottom of the support with positive virtual value ($F$ uniform on $[2,3]$, $r=3$, $\alpha=1$: printed value 1, true utility 0); step (b)'s factor is kept and the event is the winner event (`DISPROOF.md` §2)
--   - correction: (iii) $\max_{z}\phi(z)(1-F^n(z))$ → $\max_z\phi(z)\Pr[w_{\max}\ge z]$; reason: with an atom at $\bar w$ the printed objective is $0$ at $z=\bar w$ while the contract $(1-\alpha)r=\bar w$ earns $\bar w\Pr[w_{\max}=\bar w]>0$ (truncated equal-revenue $F$; `DISPROOF.md` §3); the two agree off the atom
--   - correction: (iii) $z^\star=(1-\alpha^\star)r+\theta_{\alpha^\star}$ with $\theta$ the largest monopoly price → $z^\star=(1-\alpha^\star)r+\theta$ with $\theta$ a monopoly price of $F_{\alpha^\star}$, for every maximizer $z^\star$ and some optimal $\alpha^\star$; reason: when $\phi$ is constant on an interval the largest monopoly price is the right end of the flat piece while $z^\star$ is its left end (`DISPROOF.md` §4)
--   - reading: $M^\star_t$ assigns to 'the agent with the maximum virtual value' → ties go to the lowest index; reason: the page leaves the tie-break open; it does not affect (ii)/(iii), where agents are interchangeable for the principal
--   - encoding: (i) optimal contract and payoff are the solution and value of the program → the identity $U(t)=$ program$(t)$ for every $t\in\mathbb R^m_+$; reason: the identity gives the same maximizers and supremum
--   - encoding: $z\in\mathrm{supp}(F)$ → $z\in$ `vvDomain` (support points where $\phi$ is a real number); reason: the only excluded support point is the bottom of the support when the density vanishes there, where $\phi=-\infty$; it never attains the maximum
--   - encoding: (iii) 'there exists an optimal contract that is linear' and $\max$ → an optimal $\alpha\in[0,1]$ attaining `optimalPayoff`, and `IsGreatest` of the program values; reason: same content; `optimalPayoff` is the supremum over contracts
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 3.1, pp. 14–15 (PDF 15–16); proof §C.2, pp. 33–36 (PDF 34–37)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 3.1 (optimal contract characterization), p. 14–15 (PDF 15–16); proof in §C.2,
pp. 33–36 (PDF 34–37).

(i) For every admissible instance and every contract `t ∈ ℝ^m_+`, the principal's equilibrium
utility is `Σ_i ⟨1 − t, γ_i⟩ · Pr_{w_t ∼ F_t}[i wins the virtual welfare maximizer on w_t]`; so the
optimal contracts and the optimal payoff are the maximizers and the supremum of that program.
(ii) With identical reward profiles `γ_i ≡ γ` (`r = Σ_j γ_j`), some linear contract `α ∈ [0, 1]` is
optimal, and for every `α ∈ [0, 1]`,
`U(α·1) = Σ_i (1 − α) r · Pr_{w∼F}[ϕ_i(w_i) ≥ (1 − α) r, i has the largest virtual value
(ties to the lowest index)]`.
(iii) With identical `γ` and identical contribution law `F`, some linear contract is optimal, the
optimal payoff is `max_{z ∈ supp F} ϕ(z)·Pr[w_max ≥ z]`, and every maximizer `z*` is
`(1 − α*) r + θ` for an optimal linear contract `α*` and a monopoly price `θ` of `F_{α*}`.

**Formalization Note.** Corrected statement (see `DISPROOF.md`): ties of virtual values (which have
positive probability under the right-endpoint atom allowed by Assumption 2.3) are resolved by the
lowest index, so the events of (i)/(ii) are the winner events and are disjoint; in (ii) the factor
`ϕ_i(z_{α,i})` of the page is replaced by `(1 − α) r`, which is what the proof's step (b) gives and
what step (c) claims they are equal to (it fails when `θ_{α,i}` is the bottom of the support with
positive virtual value), and the event `w_i ≥ z_{α,i}` by the winner event `ϕ_i(w_i) ≥ (1 − α) r`;
in (iii) `1 − F^n(z)` is read as `Pr[w_max ≥ z]` and the monopoly price `θ_{α*}` is a maximizer
of the posted revenue, not necessarily the largest. `ϕ` is a real number on `vvDomain`; the
excluded support point (the bottom of the support when the density vanishes there) has
`ϕ = −∞` and cannot attain the maximum. -/
theorem theorem_3_1 :
    -- (i) general instances
    (∀ {n m : ℕ} (I : Instance n m), Admissible I → ∀ t : Fin m → ℝ, IsContract t →
      principalUtility I t =
        ∑ i, principalShare I t i *
          ((Measure.pi fun j => contractedLaw I t j) {w | vwmWins (contractedLaw I t) w i}).toReal) ∧
    -- (ii) identical reward profiles
    (∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ), Admissible I → (∀ i, gamma I i = γ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1,
        principalUtility I (linearContract m α) =
          ∑ i, (1 - α) * (∑ j, γ j) *
            ((Measure.pi fun j => contribLaw I j)
              {w | w i ∈ vvDomain (contribLaw I i) ∧
                (1 - α) * (∑ j, γ j) ≤ virtualValue (contribLaw I i) (w i) ∧
                (∀ j, w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) ≤ virtualValue (contribLaw I i) (w i)) ∧
                (∀ j, j < i → w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) < virtualValue (contribLaw I i) (w i))}).toReal) ∧
    -- (iii) identical reward profiles and contribution distributions
    (∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → (∀ i, gamma I i = γ) → (∀ i, contribLaw I i = μ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      IsGreatest ((fun z => virtualValue μ z * survival (maxLaw μ n) z) '' vvDomain μ)
        (optimalPayoff I) ∧
      ∀ zStar ∈ vvDomain μ,
        (∀ z ∈ vvDomain μ, virtualValue μ z * survival (maxLaw μ n) z ≤
          virtualValue μ zStar * survival (maxLaw μ n) zStar) →
        ∃ α ∈ Icc (0 : ℝ) 1,
          (∀ t : Fin m → ℝ, IsContract t →
            principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
          ∃ θ : ℝ, (∀ i, IsRevenueMaximizer (contractedLaw I (linearContract m α) i) θ) ∧
            zStar = (1 - α) * (∑ j, γ j) + θ) := by sorry

end ContractMechDesigner
