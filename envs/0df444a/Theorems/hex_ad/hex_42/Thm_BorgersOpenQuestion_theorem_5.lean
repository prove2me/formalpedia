-- Prove2me | Theorems.hex_ad.hex_42.Thm_BorgersOpenQuestion_theorem_5
-- name    : BorgersOpenQuestion.theorem_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:57.837485+00:00
-- url     : https://prove2.me/theorems/ad4225d1-6351-5383-ac5a-670ea1423a4d
-- title:
--   Theorem 5 (corrected: f(θ̄) must be the common top when all agents share one at θ̄) — UD-implementation by an infinite-action mechanism
-- statement:
--   Let $I$ be finite with $|I|\ge2$ and $Z$ finite with $|Z|\ge2$. Consider any $\bar\theta\in\Theta^{\mathrm{strict}}$ and the ordinal implementation problem $[\Theta=(\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}})\cup\{\bar\theta\},\ \Omega=\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]},\ f:\Theta\to Z]$ in which $f(\tilde\theta)$ is the agents' top-ranked outcome for every $\tilde\theta\in\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}$, and, **if all agents have the same top-ranked outcome $t$ at $\bar\theta$, then $f(\bar\theta)=t$** (added premise). Then $f$ can be UD-implemented by a stochastic infinite-action mechanism (strategy sets of any size).
--
--   Differences from the source:
--   - correction: no condition on f(θ̄) → hcommon: if every agent ranks t top at θ̄ then f θ̄ = t; reason: false as printed when all agents share the top t at θ̄ and f(θ̄) ≠ t: e.g. I = {1,2}, Z = {a,b,c}, θ̄: 1: a≻b≻c, 2: a≻c≻b, f(θ̄) = b; a profile s ∈ UD(M, u^θ̃) with g(s) = a at θ̃ = θ[a≻b≻c] gives each agent its top a at θ̄, so s ∈ UD(M, u^θ̄) and a ∈ g[UD(M, u^θ̄)] = {b}; the proof's step (23) fails exactly there (PDF p. 19); the premise excludes exactly these instances (DISPROOF.md)
--   - reading: θ used both for the fixed state and as the bound variable in Ω ≡ ∪_{θ∈Θ} Ω[θ, R] → fixed state θbar; Ω = repUnion Θ; reason: notation clash in the printed statement; the proof (pp. 19–21) treats θ as the fixed state and Ω as all representations of all states of Θ
--   - encoding: stochastic infinite-action mechanism (strategy sets of any size) → ∃ strategy types S : I → Type w (the universe of Z), no finiteness, and g; reason: Lean convention; the proof's S_i = Z × ℕ × Z and every finite set fit, and finite-action mechanisms are allowed as on p. 18
--   - encoding: SCF f : Θ → Z → total f : (I → Z → Z → Prop) → Z used only on Θ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Theorem 5, p. 19

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Theorem 5 (corrected: common top at `θ̄` must be `f(θ̄)`)** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Theorem 5, p. 19).
Consider any `θ̄ ∈ Θstrict` and the ordinal implementation problem
`[Θ = (Θuna ∩ Θstrict) ∪ {θ̄}, Ω = ∪_{θ∈Θ} Ω[θ, ℝ], f : Θ → Z]` with `f(θ̃)` the agents' top-ranked
outcome for every `θ̃ ∈ Θuna ∩ Θstrict`. **Added premise (correction):** if all agents have the
same top-ranked outcome `t` at `θ̄`, then `f(θ̄) = t`. Then `f` can be UD-implemented by a
stochastic infinite-action mechanism.

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite, `|I| ≥ 2`, `|Z| ≥ 2`.
* The printed statement reuses `θ` for the fixed state and the bound variable of
  `Ω ≡ ∪_{θ∈Θ} Ω[θ, ℝ]`; the fixed state is `θbar` (notation repair).
* Correction: as printed the theorem is false when every agent has the same top `t` at `θ̄` and
  `f(θ̄) ≠ t` (e.g. `I = {1, 2}`, `Z = {a, b, c}`, `θ̄`: 1: `a ≻ b ≻ c`, 2: `a ≻ c ≻ b`,
  `f(θ̄) = b`): any UD-implementing mechanism has a profile `s ∈ UD(M, u^θ̃)` with `g(s) = t` at a
  unanimous state `θ̃` with top `t`, and every `s_i` gives `i` its top against `s_{-i}` at `θ̄`, so
  `s ∈ UD(M, u^θ̄)` and `t ∈ g[UD(M, u^θ̄)] = {f(θ̄)}`. The premise `hcommon` excludes exactly
  these cases; the paper's step (23) fails there. See DISPROOF.md.
* "Infinite-action mechanism" (Section 6) means strategy sets of any size: the conclusion is the
  existence of strategy types `S : I → Type w` (the universe of `Z`; no finiteness required) and
  `g` with `UDImplements`. -/
theorem theorem_5.{w} {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (θbar : I → Z → Z → Prop) (hθbar : θbar ∈ strictDomain I Z)
    (f : (I → Z → Z → Prop) → Z)
    (hf : ∀ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ (i : I) (z : Z), θ i (f θ) z)
    (hcommon : ∀ t : Z, (∀ (i : I) (z : Z), θbar i t z) → f θbar = t) :
    ∃ (S : I → Type w) (g : ((i : I) → S i) → Lottery Z),
      UDImplements ((unaDomain I Z ∩ strictDomain I Z) ∪ {θbar})
        (repUnion ((unaDomain I Z ∩ strictDomain I Z) ∪ {θbar})) f g := by sorry

end BorgersOpenQuestion
