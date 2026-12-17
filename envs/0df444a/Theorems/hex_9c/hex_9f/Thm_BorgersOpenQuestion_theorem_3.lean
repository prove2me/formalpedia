-- Prove2me | Theorems.hex_9c.hex_9f.Thm_BorgersOpenQuestion_theorem_3
-- name    : BorgersOpenQuestion.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:41.465651+00:00
-- url     : https://prove2.me/theorems/9c9fd9f3-85c0-56d3-89d0-ffb832f69b1a
-- title:
--   Theorem 3 — with two outcomes, UD∞-implementation by a stochastic mechanism is possible iff f is dictatorial
-- statement:
--   Suppose $|Z|=2$. In a cardinal implementation problem $[\Theta,\Omega,f:\Theta\to Z]$ (finite agents $I$ with $|I|\ge2$, finite outcomes $Z$ with $|Z|\ge2$; $\Theta\subseteq\Theta^*$, $\Omega\subseteq\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$, $\Omega_\theta\ne\emptyset$ for every $\theta\in\Theta$) such that $f$ is surjective and $\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}\subseteq\Theta\subseteq\Theta^{\mathrm{strict}}$, $f$ can be UD$^\infty$-implemented by a stochastic mechanism (finite strategy sets) if and only if $f$ is dictatorial.
--
--   Differences from the source:
--   - encoding: SCF f : Θ → Z; f surjective → total f : (I → Z → Z → Prop) → Z used only on Θ; Set.SurjOn f Θ univ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: stochastic mechanism with finite strategy sets S_i (footnote 1) → strategy types S : I → Type u with ∀ i, Finite (S i), u an arbitrary universe; reason: Lean convention; every finite strategy set is in bijection with such a type, and implementability is invariant under relabelling strategies
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Theorem 3, p. 11

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Theorem 3** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Theorem 3, p. 11). Suppose `|Z| = 2`. In any cardinal
implementation problem `[Θ, Ω, f : Θ → Z]` such that `f` is surjective and
`Θuna ∩ Θstrict ⊆ Θ ⊆ Θstrict`, `f` can be UD∞-implemented by a stochastic mechanism if and only
if `f` is dictatorial.

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite, `|I| ≥ 2`; `|Z| = 2` is the theorem's hypothesis
  (it implies the standing `|Z| ≥ 2`).
* A cardinal implementation problem `[Θ, Ω, f]` is `IsCardinalProblem Θ Ω` with `f` a total
  function used on `Θ` only; "`f` surjective" is `Set.SurjOn f Θ univ`.
* "`f` can be UD∞-implemented by a stochastic mechanism" is the existence of finite strategy types
  `S : I → Type u` (footnote 1, p. 5; arbitrary universe `u`) and `g` with
  `UDInfImplements Θ Ω f g`. Both directions are stated. -/
theorem theorem_3 {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ2 : Fintype.card Z = 2)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z) :
    (∃ (S : I → Type u) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
        UDInfImplements Θ Ω f g) ↔ IsDictatorial Θ f := by sorry

end BorgersOpenQuestion
