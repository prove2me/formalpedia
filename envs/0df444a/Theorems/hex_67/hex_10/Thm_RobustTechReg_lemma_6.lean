-- Prove2me | Theorems.hex_67.hex_10.Thm_RobustTechReg_lemma_6
-- name    : RobustTechReg.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:54.091049+00:00
-- url     : https://prove2.me/theorems/67108f30-6a08-52c4-bbbb-434f2a6c2320
-- title:
--   Lemma 6 — latest solutions of (OSP-$\varepsilon_n$) increase to $\bar\ell$
-- statement:
--   **Lemma 6.** In the setting of the proof of Lemma 5 ($\ell_0\le\bar\ell$ a $\mathcal G$-stopping level, $A_1\subseteq\{\theta=1\}$), for any decreasing sequence $\varepsilon_n\downarrow0$ with latest solutions $s_{\varepsilon_n}$ of (OSP-$\varepsilon_n$), $s_{\varepsilon_n}\uparrow\bar\ell$ as $n\to\infty$ (a.s. nondecreasing in $n$ and converging to $\bar\ell$ a.s.).
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - generalization: A₁* = {φ_ℓ₀ < φ_ℓ̄} ∩ {θ = 1} → any measurable A₁ ⊆ {θ = 1}; reason: the proof uses only measurability of A₁, A₁ ⊆ {θ = 1} and P(Z^ε = 1) → 0
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 6, p. 62

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_94.hex_ac.Def_RobustTechReg_SolvesOSP

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 6** (arXiv:2408.17398v2, Lemma 6, p. 62). For any decreasing sequence `εₙ ↓ 0`, let
`s_{εₙ}` be the latest stopping level that solves (OSP-`εₙ`) for every `n`. Then `s_{εₙ} ↑ ℓ̄`.

**Formalization Note** Context of the proof of Lemma 5: `ℓ₀ ≤ ℓ̄` is a `G`-stopping level, `A₁` a
measurable event on which `θ = 1`, and `ℓ̄` the a.s. unique direct-experimentation solution (so that
(OSP-0) is uniquely solved by `ℓ̄`). `s_{εₙ} ↑ ℓ̄` means: a.s. nondecreasing in `n` and converging
to `ℓ̄` a.s. -/
theorem lemma_6 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (A : Set Ω) (hA : MeasurableSet A)
    (hAθ : A ⊆ {ω | M.θ ω = 1}) (ℓ₀ : Ω → L.Lvl) (hℓ₀ : IsStopLevel S.G ℓ₀)
    (hℓ₀le : ∀ᵐ ω ∂M.P, ℓ₀ ω ≤ ℓbar ω) (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n) (hεanti : Antitone ε)
    (hεlim : Tendsto ε atTop (𝓝 0)) (s : ℕ → Ω → L.Lvl)
    (hs : ∀ n, IsLatestOSP S A (ε n) ℓ₀ (s n)) :
    (∀ n, ∀ᵐ ω ∂M.P, s n ω ≤ s (n + 1) ω) ∧
      ∀ᵐ ω ∂M.P, Tendsto (fun n => ((s n ω : L.Lvl) : ℝ)) atTop (𝓝 ((ℓbar ω : L.Lvl) : ℝ)) := by sorry

end RobustTechReg
