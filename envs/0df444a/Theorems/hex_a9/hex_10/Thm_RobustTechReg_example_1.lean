-- Prove2me | Theorems.hex_a9.hex_10.Thm_RobustTechReg_example_1
-- name    : RobustTechReg.example_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:34.376412+00:00
-- url     : https://prove2.me/theorems/a9100d2f-1c69-5c2a-ac07-7e04f805a911
-- title:
--   Example 1 (Worst-case under CRRA utility) — unbounded loss iff $(\gamma_P-1)/(\gamma_A-1)>1+a/b$ (corrected: interior prior)
-- statement:
--   **Example 1 (Worst-case under CRRA utility).** Agent and principal have CRRA preferences over consumption with $\gamma_P>\gamma_A\ge1$, $c(1,l)=e^{al}$, $c(0,l)=e^{-bl}$, $a,b>0$, the principal does not learn, and the prior is interior. For any linear Pigouvian tax $\varphi_l=\alpha l$, $\alpha>0$, with $U_\varphi=g\circ V$ for an increasing convex $g$, as the technology space $[0,L]$ grows, $\lim_{L\to\infty}\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]=-\infty$ iff $(\gamma_P-1)/(\gamma_A-1)>1+a/b$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: the prior is not restricted → 0 < µ_{0−} < 1; reason: for µ₀ = 1 the agent develops to L and the payoff V(1,L) → 1/(γ_P − 1) stays bounded, for µ₀ = 0 she never develops; in both the ratio condition can hold. The computation on p. OA-14 carries the factor µ₀ and F(L) = 1 − µ₀. Excluded: degenerate priors
--   - encoding: (γ_P − 1)/(γ_A − 1) > 1 + a/b → (1 + a/b)(γ_A − 1) < γ_P − 1; reason: equivalent for γ_A > 1; for γ_A = 1 the printed ratio is +∞ and both sides hold
--   - reading: "as L → ∞" with unspecified technology spaces → the spaces [0, L]; reason: the computation integrates over [0, L] (Online Appendix III.2)
--   - encoding: CRRA utility over consumption → (c^{1−γ} − 1)/(1 − γ), log c for γ = 1; reason: normalized so that zero technology gives zero utility (footnote 5)
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Example 1, p. 36

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_ea.hex_23.Def_RobustTechReg_crraPayoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Example 1 (Worst-case under CRRA utility)** (arXiv:2408.17398v2, Example 1, p. 36; corrected:
interior prior). Principal and agent have CRRA preferences over consumption with risk aversion
`γ_P > γ_A ≥ 1`, consumption `c(1,l) = exp(a·l)`, `c(0,l) = exp(−b·l)` with `a, b > 0`, and the
principal does not learn. For any linear Pigouvian tax `φ_l = α·l` that satisfies the condition of
Theorem 4 (`U_φ = g ∘ V` with `g` increasing convex), as the technology space `[0, L]` grows,
`lim_{L→∞} inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U))] = −∞` iff `(γ_P − 1)/(γ_A − 1) > 1 + a/b`.

**Formalization Note** The ratio condition is written `(1 + a/b)(γ_A − 1) < γ_P − 1`, which reads
`+∞ > 1 + a/b` (always true) when `γ_A = 1`. The prior is interior, `0 < µ₀ < 1`: for `µ₀ = 1` the
agent develops to `L` with `V(1,L) → 1/(γ_P − 1)`, and for `µ₀ = 0` she never develops, so the payoff
stays bounded although the ratio condition can hold. The tax slope is `α > 0` (§4, p. 34). -/
theorem example_1 {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (γP γA a b α : ℝ)
    (hγA : 1 ≤ γA) (hγ : γA < γP) (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hprior : 0 < M.prior ∧ M.prior < 1) (hMv : M.v = crraPayoff γP a b)
    (hcond : ∃ g : ℝ → ℝ, StrictMono g ∧ ConvexOn ℝ Set.univ g ∧ ∀ l : ℝ, 0 ≤ l →
      (crraPayoff γA a b).good l - α * l = g (M.v.good l) ∧
        (crraPayoff γA a b).bad l - α * l = g (M.v.bad l))
    (Ls : ℝ → TechSpace) (hLs : ∀ x, 0 < x → (Ls x).carrier = Set.Icc 0 x)
    (S : (x : ℝ) → Setting M (Ls x)) (hS : ∀ x, NoPrincipalLearning (S x)) :
    Tendsto (fun x => worstL (S x) (crraPayoff γA a b) (linearTax (Ls x) α)) atTop (𝓝 ⊥) ↔
      (1 + a / b) * (γA - 1) < γP - 1 := by sorry

end RobustTechReg
