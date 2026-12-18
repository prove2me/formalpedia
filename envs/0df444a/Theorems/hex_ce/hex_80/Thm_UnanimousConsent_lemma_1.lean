-- Prove2me | Theorems.hex_ce.hex_80.Thm_UnanimousConsent_lemma_1
-- name    : UnanimousConsent.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:27.761093+00:00
-- url     : https://prove2.me/theorems/ce80e544-b343-50b1-8609-bad55388c7a3
-- title:
--   Lemma 1 — if Problem (P2) has a solution, it has a bang-bang solution
-- statement:
--   **Lemma 1.** If Problem (P2) admits a solution, it must also admit a bang-bang solution (a solution that takes values only in $0$ and $1$).
--
--   Problem (P2) at the cutoff type $\lambda^*\in\Lambda$: $\max_\omega\int_\Theta u\omega\,dG\cdot\Pr[\lambda\ge\lambda^*]$ s.t. $\int_\Theta u(1-\omega)\,dG\le0$, $\int_\Theta v(\theta,\lambda^*)\omega(\theta)\,dG\ge0$, over measurable $\omega:\Theta\to[0,1]$.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - reading: λ* is "taken as given" (p. 28) → every λ* ∈ Λ; reason: the cutoff type of the proof is a type
--   - encoding: solutions ω : Θ → [0, 1], Pr[λ ≥ λ*] → measurable ω : ℝ → [0, 1] (only values on Θ enter); F([λ*, ∞)); reason: same instances
--   - encoding: bang-bang: values only 0 and 1 → ω θ ∈ {0, 1} for every θ ∈ Θ; reason: values off Θ never enter
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Lemma 1, p. 27 (PDF 28)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_c6.hex_62.Def_UnanimousConsent_P1P2

open MeasureTheory Set

namespace UnanimousConsent

/-- **Lemma 1** (arXiv:2405.18521v3, p. 27). If Problem (P2) admits a solution, it also admits a
bang-bang solution (one that takes only the values `0` and `1`), for every cutoff type
`λ* ∈ Λ`. -/
theorem lemma_1 (E : Env) (hE : E.Standing) (ls : ℝ) (hls : ls ∈ E.Λ)
    (h : ∃ ω, E.SolvesP2 ls ω) :
    ∃ ω, E.SolvesP2 ls ω ∧ ∀ θ ∈ stateSpace, ω θ = 0 ∨ ω θ = 1 := by sorry

end UnanimousConsent
