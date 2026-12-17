-- Prove2me | Theorems.hex_4d.hex_ac.Thm_BorgersOpenQuestion_lemma_5
-- name    : BorgersOpenQuestion.lemma_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:57.153503+00:00
-- url     : https://prove2.me/theorems/4daca682-e82d-5d96-b43b-0564662bf7f3
-- title:
--   Lemma 5 — in M̂ every round k ≥ 2 leaves exactly {f̂(θ)}, so f̂ is UD∞-implemented
-- statement:
--   Consider the ordinal implementation problem $[\hat\Theta,\hat\Omega,\hat f]$ of p. 15: two agents $i_1,i_2$, outcomes $\{a,b,c\}$, $\hat\theta$ with $i_1: b\succ a\succ c$ and $i_2: c\succ a\succ b$, $\hat\Theta=(\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}})\cup\{\hat\theta\}$, $\hat\Omega=\bigcup_{\theta\in\hat\Theta}\Omega^{[\theta,\mathbb R]}$, $\hat f(\theta)$ the common top outcome for $\theta\in\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}$ and $\hat f(\hat\theta)=a$, and the mechanism $\hat M$ of the table on p. 15. Then $UD^k_i(\hat M,u^\theta)=\{\hat f(\theta)\}$ for every agent $i$, every $\theta\in\hat\Theta$, every $u^\theta\in\hat\Omega_\theta$ and every $k\ge2$; i.e., $\hat f$ is UD$^\infty$-implemented by $\hat M$.
--
--   Differences from the source:
--   - encoding: the SCF f̂ defined by cases on Θ̂ → any f with f θ̂ = a and f θ weakly top-ranked by every agent on Θuna ∩ Θstrict; reason: these two conditions determine f on Θ̂ (the common top of a unanimous strict state is unique), and values off Θ̂ are never used
--   - encoding: agents I = {i1, i2}, outcomes {a, b, c} → Fin 2 with i1 = 0, i2 = 1; the inductive type Outcome3; reason: Lean convention; the same two-agent three-outcome environment
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Lemma 5, p. 15

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation
import Definitions.hex_03.hex_2e.Def_BorgersOpenQuestion_Lemma5Env

universe u

namespace BorgersOpenQuestion

/-- **Lemma 5** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Lemma 5, p. 15). In the ordinal implementation problem
`[Θ̂, Ω̂, f̂]` (two agents `i1, i2`, outcomes `Z = {a, b, c}`, `Θ̂ = (Θuna ∩ Θstrict) ∪ {θ̂}`,
`Ω̂ = ∪_{θ∈Θ̂} Ω[θ, ℝ]`, `f̂(θ)` the common top outcome on `Θuna ∩ Θstrict` and `f̂(θ̂) = a`),
`UD^k_i(M̂, u^θ) = {f̂(θ)}` for every agent `i`, every `θ ∈ Θ̂`, every `u^θ ∈ Ω̂_θ` and every
`k ≥ 2` (equation (20)); i.e. `f̂` is UD∞-implemented by `M̂`.

**Formalization Note.**
* Agents are `Fin 2` (`i1 = 0`, `i2 = 1`), outcomes `Outcome3`; `thetaHat`, `ThetaHat`, `OmegaHat`
  and the mechanism `ghat` (strategy sets `Ŝ_i = Z`) are defined in `Def_BorgersOpenQuestion_Lemma5Env`
  from p. 15.
* `f̂` is any `f` with `f θ̂ = a` and, on `Θuna ∩ Θstrict`, `f θ` ranked weakly above every outcome
  by every agent (the common top `z^θ`); these two conditions determine `f` on `Θ̂`, and values off
  `Θ̂` are never used.
* `udk ghat u k i` is the paper's `UD^k_i(M̂, u)` for `k ≥ 1`; a strategy of `i` is an outcome, so
  `{f̂(θ)}` is a set of strategies.
* The "i.e." clause is stated as the second conjunct `UDInfImplements ThetaHat OmegaHat f ghat`. -/
theorem lemma_5 (f : (Fin 2 → Outcome3 → Outcome3 → Prop) → Outcome3)
    (hfhat : f thetaHat = Outcome3.a)
    (hfuna : ∀ θ ∈ unaDomain (Fin 2) Outcome3 ∩ strictDomain (Fin 2) Outcome3,
      ∀ (i : Fin 2) (z : Outcome3), θ i (f θ) z) :
    (∀ (i : Fin 2), ∀ θ ∈ ThetaHat, ∀ u ∈ omegaAt OmegaHat θ, ∀ k : ℕ, 2 ≤ k →
        udk ghat u k i = {f θ}) ∧
      UDInfImplements ThetaHat OmegaHat f ghat := by sorry

end BorgersOpenQuestion
