-- Prove2me | Theorems.hex_c4.hex_eb.Thm_RobustTechReg_theorem_4_v2
-- name    : RobustTechReg.theorem_4_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:14.721307+00:00
-- url     : https://prove2.me/theorems/c4ebd658-0b48-5774-b561-2d1914646cb6
-- title:
--   Theorem 4 — worst-case learning is weak optimism; without a hard limit dual robustness is arbitrarily important (corrected)
-- statement:
--   **Theorem 4.** Suppose the principal does not learn.
--
--   (i) *Form.* If the agent's preference $U\in\mathcal U$ is known, then for any mechanism $\varphi\in\Phi$ such that $U_\varphi=g\circ V$ for an increasing convex $g$, the worst-case learning process is a bad news process that induces weak optimism for $U_\varphi$: some $\mathcal F\in\mathfrak F$ inducing weak optimism for $U_\varphi$ attains $\inf_{\mathcal F'}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F',U))]$ — provided the weak-optimism path $\gamma$ of Definition 4 is nondecreasing and right-continuous and starts at or above the prior, $\gamma(\min\mathcal L)\ge\mu_{0-}$.
--
--   (ii) *Importance.* Suppose $0<\mu_{0-}<1$. If $U$ is also chosen adversarially, then for any mechanisms $\varphi$ that do not impose a hard limit (one on each technology space with maximum $L$), $\lim_{L\to\infty}\inf_{\mathcal F\in\mathfrak F,U\in\mathcal U}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))]=-\infty$ whenever $\lim_{L\to\infty}|V(0,L)/V(1,L)|=+\infty$. Here $\Phi$ is the set of adaptive mechanisms (conditions (i)–(iii) of §2.4, progressively measurable) for which the agent's problem (O) has a largest solution $\ell^*(\varphi,\mathcal F,U)$ for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$, and (L), (D) and dominance are taken over this $\Phi$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - correction: Φ is the set of processes satisfying (i)–(iii) of §2.4, and ℓ*(φ,F,U) exists for every φ ∈ Φ (footnote 26, Online Appendix VI.1) → Φ is the set of progressively measurable processes satisfying (i)–(iii) for which the agent's problem (O) has a largest solution for every (F,U) (InPhi_v2); reason: the existence claim fails for some processes satisfying (i)–(iii), e.g. an infinite subsidy at a level that is not the last non-prohibited one, where every stopping level reaching it with positive probability is optimal; for mechanisms in the restricted class the largest solution is the one the paper refers to, and the convention used for the remaining mechanisms (payoff 0) no longer enters the statement
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: (i) for every φ with U_φ = g ∘ V, the worst case is a bad news process inducing weak optimism → (i) under the premise that the weak-optimism path γ of Definition 4 is nondecreasing and right-continuous (an admissible continuation path in the sense of Definition 3); reason: without it no learning process induces weak optimism: with v(1,l) = l, v(0,l) = −2l, g = id, φ = 0, L = [0,1], µ₀ = 1/2, l*_{U_φ}(µ₀) = 0 and µ*_{U_φ}(0) = 0, so γ(0) = 0 < µ₀ and no posterior martingale with E[µ₀-level beliefs] = µ₀ stays in {0, γ(0)}; the same happens for a discrete L whenever µ₀ lies strictly inside a step of l*_{U_φ}. Excluded: exactly the cases where the printed path is not a belief path
--   - reading: "the agent's preference U is known", "mechanism φ such that U_φ = g ∘ V" → u ∈ 𝓤 fixed; U_φ(θ,l) = u(θ,l) − φ_l (deterministic, since G is trivial) equal to g(v(θ,l)) at every level; reason: §4 works under no principal learning, where mechanisms are deterministic
--   - generalization: (ii) "for any mechanism φ which does not impose a hard limit" as L → ∞ → any family of technology spaces with maximum L and any family of mechanisms φ_L without a hard limit; reason: a single mechanism restricted to growing spaces is a special case of a family
--   - correction: (i) additionally requires γ(min L) ≥ µ_{0−}; reason: on a discrete L monotonicity and right-continuity of γ do not make it a belief path from the prior: for L = {0,1}, v(1,l) = l, v(0,l) = −2l, g = id, φ = 0, µ_{0−} = 1/2 one has l*(µ_{0−}) = 0 and γ = (0, 1), so a bad news process with this path would have belief 0 at level 0. Excluded: the cases where the printed path starts below the prior
--   - correction: (ii) for every prior → (ii) for 0 < µ_{0−} < 1; reason: if µ_{0−} = 1 the principal's payoff is V(1,·) ≥ 0 under every mechanism, and if µ_{0−} = 0 the agent stops at the lowest level under φ = 0, so the worst-case payoff does not diverge. Excluded: the two degenerate priors
--
--   **Formalization Note.** This statement supersedes `RobustTechReg.theorem_4`, which was disproved in part (ii) (a degenerate prior, and mechanisms with an ill-posed agent problem evaluated by convention). Part (i) of the superseded statement also fails on a discrete technology space, as explained above.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 4, p. 32

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 4** (arXiv:2408.17398v2, Theorem 4, p. 32; corrected in (i)). Under no principal learning:

(i) *Form.* If the agent's preference `U` is known, then for any mechanism `φ` with `U_φ = g ∘ V` for
an increasing convex `g`, the worst-case learning process is a bad news process that induces weak
optimism for `U_φ`: some `F ∈ 𝓕` inducing weak optimism for `U_φ` attains
`inf_{F'} E[V(µ_{ℓ*}, ℓ*(φ,F',U))]`. (Corrected: provided the weak-optimism path `γ` of Definition 4
is an admissible continuation path from the prior, i.e. nondecreasing and right-continuous, as
Definition 3 requires, and `γ` at the lowest level is at least the prior `µ₀`.)

(ii) *Importance.* If `U` is also chosen adversarially, then for any mechanisms `φ` (one for each
technology space with maximum `L`) that do not impose a hard limit,
`lim_{L→∞} inf_{F ∈ 𝓕, U ∈ 𝓤} E[V(µ_{ℓ*}, ℓ*(φ,F,U))] = −∞` if `lim_{L→∞} |V(0,L)/V(1,L)| = +∞`.

**Formalization Note** In (i) `U_φ(θ,l) = u(θ,l) − φ_l` (a deterministic mechanism, since the
principal does not learn). Without the admissibility premise the claim fails: if
`µ*_{U_φ}(l*_{U_φ}(µ₀)) < µ₀` (e.g. `v(1,l) = l`, `v(0,l) = −2l`, `g = id`, `φ = 0`, `L = [0,1]`,
`µ₀ = 1/2`, where `l*(µ₀) = 0` and `µ*(0) = 0`), the path of Definition 4 starts below the prior
and no belief martingale follows it. On a discrete `L` monotonicity and right-continuity alone do
not exclude this (same payoffs on `L = {0, 1}`: `γ = (0, 1)`), hence the premise `µ₀ ≤ γ(min L)`.
In (ii) the technology spaces `Ls x` have maximum `x`; the statement is uniform over every such
family, and both states have positive prior probability (if `µ₀ = 1` no harm can occur, and if
`µ₀ = 0` the agent has no reason to develop the technology).

`Φ` is the class `InPhi_v2` (conditions (i)–(iii) of §2.4, progressive measurability, and existence
of the largest solution of (O) for every `(F, U)`). This supersedes `RobustTechReg.theorem_4`. -/
theorem theorem_4_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} :
    (∀ S : Setting M L, NoPrincipalLearning S → ∀ u ∈ AgentPrefs M.v,
      ∀ φ : L.Lvl → Ω → EReal, InPhi_v2 S φ →
      ∀ g : ℝ → ℝ, StrictMono g → ConvexOn ℝ Set.univ g →
      (∀ (l : L.Lvl) (ω : Ω), ((u.good l : ℝ) : EReal) - φ l ω = ((g (M.v.good l) : ℝ) : EReal) ∧
        ((u.bad l : ℝ) : EReal) - φ l ω = ((g (M.v.bad l) : ℝ) : EReal)) →
      Monotone (woPath (M.v.comp g) L M.prior) →
      M.prior ≤ woPath (M.v.comp g) L M.prior L.bot →
      (∀ l, ContinuousWithinAt (woPath (M.v.comp g) L M.prior) (Set.Ici l) l) →
      ∃ F : Learning S, InducesWeakOptimism S F (M.v.comp g) ∧
        ∀ F' : Learning S, outcome S F u φ ≤ outcome S F' u φ) ∧
    (0 < M.prior → M.prior < 1 →
      ∀ Ls : ℝ → TechSpace, (∀ x, 0 < x → (Ls x).top = x) →
      ∀ S : (x : ℝ) → Setting M (Ls x), (∀ x, NoPrincipalLearning (S x)) →
      ∀ φ : (x : ℝ) → (Ls x).Lvl → Ω → EReal, (∀ x, InPhi_v2 (S x) (φ x)) →
      (∀ x, ¬ ImposesHardLimit (S x) (φ x)) →
      Tendsto (fun x => |M.v.bad x / M.v.good x|) atTop atTop →
      Tendsto (fun x => worstD (S x) (φ x)) atTop (𝓝 ⊥)) := by sorry

end RobustTechReg
