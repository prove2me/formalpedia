-- Prove2me | Theorems.hex_64.hex_74.Thm_RobustTechReg_theorem_2_v2
-- name    : RobustTechReg.theorem_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:47.056532+00:00
-- url     : https://prove2.me/theorems/647480eb-48dd-5615-a54b-8cf1f8149d01
-- title:
--   Theorem 2 — $\varphi^*$ is undominated and, when $\bar\ell<L$, dominates every other regular dually-robust mechanism
-- statement:
--   **Theorem 2.** The adaptive sandbox $\varphi^*$ is undominated. If the regulator chooses among regular mechanisms, all other dually-robust mechanisms are dominated by $\varphi^*$: suppose that both states have positive prior probability ($0<\mu_{0-}<1$) and that $\bar\ell<L$ almost surely, where $L=\max\mathcal L$. Then every dually-robust, regular mechanism without infinite subsidies ($\varphi_s>-\infty$ almost surely at every $\mathcal G$-stopping level $s$) that is not equivalent to $\varphi^*$ is dominated by $\varphi^*$. Here $\Phi$ is the set of adaptive mechanisms (conditions (i)–(iii) of §2.4, progressively measurable) for which the agent's problem (O) has a largest solution $\ell^*(\varphi,\mathcal F,U)$ for every $(\mathcal F,U)\in\mathfrak F\times\mathcal U$, and (L), (D) and dominance are taken over this $\Phi$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - correction: Φ is the set of processes satisfying (i)–(iii) of §2.4, and ℓ*(φ,F,U) exists for every φ ∈ Φ (footnote 26, Online Appendix VI.1) → Φ is the set of progressively measurable processes satisfying (i)–(iii) for which the agent's problem (O) has a largest solution for every (F,U) (InPhi_v2); reason: the existence claim fails for some processes satisfying (i)–(iii), e.g. an infinite subsidy at a level that is not the last non-prohibited one, where every stopping level reaching it with positive probability is optimal; for mechanisms in the restricted class the largest solution is the one the paper refers to, and the convention used for the remaining mechanisms (payoff 0) no longer enters the statement
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - reading: "all other dually-robust mechanisms" → dually-robust regular mechanisms not equivalent to φ* (EquivMech: φ = φ* + α, α known at the lowest level); reason: equivalent mechanisms induce the same stopping levels and payoffs and cannot be dominated; the proof of Theorem 2 (p. 68) concludes with equivalence in this sense
--   - correction: all other regular dually-robust mechanisms are dominated by φ* → stated for 0 < µ_{0−} < 1 and mechanisms with φ_s > −∞; reason: if µ_{0−} = 1 the agent develops the largest level under every non-prohibitive mechanism and all payoffs coincide (similarly for µ_{0−} = 0), so nothing is strictly dominated; a floor at ℓ̄ (φ_ℓ̄ = −∞) together with the limit can induce the same stopping levels as φ* for every (F,U) without being equivalent to it. The paper restricts attention to φ_s > −∞ after Lemma 3 (Appendix A.4). Excluded: degenerate priors and mechanisms with infinite subsidies
--   - correction: the domination claim for every ℓ̄ → stated for ℓ̄ < L almost surely, the case treated by the main proof (Appendix A.5); reason: when ℓ̄ = L the limit condition of Proposition 1 is empty and a single-peaked tax that vanishes at the lowest level and at L but is positive at intermediate levels is dually-robust and regular, is not equivalent to φ*, and is not dominated by φ*: for L = {0, 1/2, 1}, v(1,l) = l, v(0,l) = −l, µ_{0−} = 0.6, no principal learning and φ = (0, 5, 0), an agent with g(x) = max(x, x/2) who receives a discouraging signal at level 0 stops at 0 under φ but continues to 1/2 under φ*, which is worse for the principal. The extension of the proof to P(ℓ̄ < L) > 0 in the Online Appendix relies on Lemma 14, which is stated for a continuous technology space
--
--   **Formalization Note.** This statement supersedes `RobustTechReg.theorem_2`, which was disproved because its class $\Phi$ contained mechanisms for which (O) has no largest solution and whose payoff was then $0$ by convention. The restriction to $\bar\ell<L$ is a restriction of the source claim, not only of the formalization; the case $P(\bar\ell=L)>0$ is left out.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2, p. 21

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Theorem 2** (arXiv:2408.17398v2, Theorem 2, p. 21). The adaptive sandbox `φ*` is undominated.
If the regulator chooses among regular mechanisms, all other dually-robust mechanisms are dominated
by `φ*`: every dually-robust regular mechanism that is not equivalent to `φ*` is dominated by `φ*`.

**Formalization Note** "Other" mechanisms are those not equivalent to `φ*` (`EquivMech`, §2.4): an
equivalent mechanism induces the same stopping levels and payoffs, so it cannot be dominated.
`ℓ̄` is the a.s. unique solution of the direct experimentation problem (standing assumption, p. 16).

`Φ` is the class `InPhi_v2` (conditions (i)–(iii) of §2.4, progressive measurability, and existence
of the largest solution of (O) for every `(F, U)`). The second claim is stated in the case treated
by the proof in Appendix A.5: both states have positive prior probability, the direct-experimentation
level stays below the largest level (`ℓ̄ < L` a.s.), and `φ` gives no infinite subsidy
(`φ_s > −∞`, the class the proofs focus on after Lemma 3). Each restriction is needed:
* if `µ_{0−} = 1` the agent always develops the largest level and no mechanism is dominated;
* a floor at `ℓ̄` (`φ_ℓ̄ = −∞`) combined with the limit can reproduce the sandbox payoffs exactly;
* if `ℓ̄ = L` a single-peaked tax that vanishes at the lowest and the largest level (and is
  positive in between) is dually-robust and regular but is not dominated by `φ*`.
This supersedes `RobustTechReg.theorem_2`. -/
theorem theorem_2_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    Undominated_v2 S (sandbox ℓbar) ∧
      (0 < M.prior → M.prior < 1 → (∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top) →
        ∀ φ, SolvesD_v2 S φ → NoInfSubsidy S φ → IsRegular S φ →
          ¬ EquivMech S φ (sandbox ℓbar) → Dominates S (sandbox ℓbar) φ) := by sorry

end RobustTechReg
