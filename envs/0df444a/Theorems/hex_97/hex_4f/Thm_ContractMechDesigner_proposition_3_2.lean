-- Prove2me | Theorems.hex_97.hex_4f.Thm_ContractMechDesigner_proposition_3_2
-- name    : ContractMechDesigner.proposition_3_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:32.630454+00:00
-- url     : https://prove2.me/theorems/974fb459-aed3-5748-9abe-6c35424a877d
-- title:
--   Proposition 3.2 (corrected: threshold payment) — the intermediary's optimal mechanism is the virtual welfare maximizer
-- statement:
--   For an admissible instance and a contract $t\in\mathbb R^m_+$, the mechanism $M^\star_t$ — transform reported costs into contracted contributions $w_{t,i}=\langle t,\gamma_i\rangle-c_i$, assign the task to an agent of maximum virtual value $\phi_{t,i}(w_{t,i})$ unless all are negative, and pay the winner $\langle t,\gamma_i\rangle$ minus her threshold contracted contribution — is feasible, DSIC and ex-post IR, and maximizes the intermediary's expected utility among all feasible, DSIC, ex-post IR mechanisms.
--
--   Differences from the source:
--   - correction: payment $\langle t,\gamma_i\rangle-\phi_{t,i}^{-1}(\max_{j\ne i}(\phi_{t,j}(w_{t,j}))^+)$ with $\phi^{-1}(p)=\max\{z\ge0:\phi(z)\le p\}$ → $\langle t,\gamma_i\rangle$ minus the threshold contracted contribution; reason: for a flat $\phi$ (the truncated equal-revenue law, $\phi\equiv0$ on $[R^*,\bar w)$, one agent, $t=\mathbf 1$) the printed maximum is not attained and the payment exceeds the winner's value, so the printed mechanism is not ex-post IR (`DISPROOF.md` §5); the two agree when $\phi$ is strictly increasing
--   - reading: 'assign the task to the agent with the maximum virtual value' → ties to the lowest index; an agent whose virtual value is $-\infty$ (bottom of the support with vanishing density) never wins; reason: the tie-break is unspecified on the page
--   - reading: DSIC, ex-post IR on $\mathbb R^n_{\ge0}$ → DSIC and ex-post IR on the type spaces $\mathrm{supp}\,G_i$; reason: the type space of the revelation principle (footnote 8)
--   - encoding: 'maximizes the intermediary's expected utility' → among mechanisms with measurable rules and integrable payments; reason: their expected utilities must be defined
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Proposition 3.2, p. 16 (PDF 17); proof §C.1, pp. 30–33 (PDF 31–34)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Proposition 3.2 (optimal mechanism characterization), p. 16 (PDF 17); proof in §C.1,
pp. 30–33 (PDF 31–34).

For every contract `t ∈ ℝ^m_+` (and every admissible instance), the mechanism `M*_t` — the virtual
welfare maximizer on the contracted contributions `w_{t,i} = ⟨t, γ_i⟩ − c_i`, which assigns the task
to an agent of maximum virtual value `ϕ_{t,i}(w_{t,i})` unless all are negative, and pays the winner
`⟨t, γ_i⟩` minus her threshold contracted contribution — is feasible, DSIC and ex-post IR, and
maximizes the intermediary's expected utility among all such mechanisms.

**Formalization Note.** Ties among maximal virtual values go to the lowest index (the page leaves
the tie-break open). The payment is the threshold value; the page prints
`⟨t, γ_i⟩ − ϕ_{t,i}^{-1}(max_{j≠i} (ϕ_{t,j}(w_{t,j}))^+)` with `ϕ^{-1}(p) = max{z ≥ 0 : ϕ(z) ≤ p}`,
which is undefined or above the winner's value when `ϕ_{t,i}` is flat (see `DISPROOF.md`); the two
coincide when the virtual values are strictly increasing. Competing mechanisms are measurable with
integrable payments so that their expected utilities are defined. -/
theorem proposition_3_2 {n m : ℕ} (I : Instance n m) (hI : Admissible I) (t : Fin m → ℝ)
    (ht : IsContract t) :
    IsAdmissibleMechanism I (optMech I t) ∧
      ∀ M : Mechanism n, IsAdmissibleMechanism I M →
        intermediaryUtility I t M ≤ intermediaryUtility I t (optMech I t) := by sorry

end ContractMechDesigner
