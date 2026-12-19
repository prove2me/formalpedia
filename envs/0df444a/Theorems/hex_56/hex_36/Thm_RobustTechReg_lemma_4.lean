-- Prove2me | Theorems.hex_56.hex_36.Thm_RobustTechReg_lemma_4
-- name    : RobustTechReg.lemma_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:55.420781+00:00
-- url     : https://prove2.me/theorems/5636b13c-b29b-5c9b-b459-0e9ece8954e4
-- title:
--   Lemma 4 (Necessity of limit) — $E[\varphi_s\mid\mathcal G_{\bar\ell}]=+\infty$ on $\{s>\bar\ell\}$ (corrected: floor-quota exception)
-- statement:
--   **Lemma 4 (Necessity of limit).** Fix a dually-robust mechanism $\varphi\in\Phi^*$ and a $\mathcal G$-stopping level $s$. Either $\varphi$ is equivalent to the exceptional floor quota ($0$ off $\bar\ell$, $-\infty$ at $\bar\ell$), or $E[\varphi_s\mid\mathcal G_{\bar\ell}]=+\infty$ almost surely on $\{s>\bar\ell\}$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: every φ ∈ Φ* satisfies the conditional-infinite-tax conclusion → either φ is equivalent to the exceptional floor quota or it satisfies that conclusion; reason: the paper itself identifies the quota φ' = 0 off ℓ̄, −∞ at ℓ̄ as the only floor-robust equivalence class (p. 55), then restricts the proof to φ > −∞; retaining that class repairs the statement without excluding any other mechanism
--   - encoding: E[φ_s | G_ℓ̄] = +∞ under the event {s > ℓ̄} → every G_ℓ̄-event B ⊆ {ℓ̄ < s} of positive probability has E[φ_s 1_B] = +∞; reason: conditional expectation of an extended-real variable whose negative part is integrable
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Lemma 4, p. 55

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Lemma 4 (Necessity of limit)** (arXiv:2408.17398v2, Lemma 4, p. 55; corrected by the
floor-quota exception). A dually robust mechanism is either equivalent to the exceptional floor
quota or satisfies `E[φ_s | G_{ℓ̄}] = +∞` almost surely on `{s > ℓ̄}`.

**Formalization Note** `E[φ_s | G_{ℓ̄}] = +∞` on an event means that every `G_{ℓ̄}`-event of positive
probability inside it has `E[φ_s·1_B] = +∞` (`CondExpTopOn`). The source identifies the quota
`φ' = 0` off `ℓ̄`, `φ'_{ℓ̄} = −∞` as the only exceptional floor-robust equivalence class
before proving the displayed conclusion for the remaining mechanisms. -/
theorem lemma_4 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD S φ) (s : Ω → L.Lvl)
    (hs : IsStopLevel S.G s) :
    IsFloorQuota S φ ℓbar ∨
      CondExpTopOn M.P (stopSigma S.G ℓbar) (fun ω => φ (s ω) ω) {ω | ℓbar ω < s ω} := by sorry

end RobustTechReg
