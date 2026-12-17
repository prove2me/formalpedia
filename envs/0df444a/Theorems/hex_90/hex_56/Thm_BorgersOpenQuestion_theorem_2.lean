-- Prove2me | Theorems.hex_90.hex_56.Thm_BorgersOpenQuestion_theorem_2
-- name    : BorgersOpenQuestion.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:10.406111+00:00
-- url     : https://prove2.me/theorems/90567256-6958-5c5e-b17a-861c966d4174
-- title:
--   Theorem 2 — UD-implementation by a stochastic mechanism is possible iff f is dictatorial
-- statement:
--   In a cardinal implementation problem $[\Theta,\Omega,f:\Theta\to Z]$ (finite agents $I$ with $|I|\ge2$, finite outcomes $Z$ with $|Z|\ge2$; $\Theta\subseteq\Theta^*$, $\Omega\subseteq\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$, $\Omega_\theta\ne\emptyset$ for every $\theta\in\Theta$) such that $f$ is surjective and $\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}\subseteq\Theta\subseteq\Theta^{\mathrm{strict}}$, $f$ can be UD-implemented by a stochastic mechanism (finite strategy sets) if and only if $f$ is dictatorial.
--
--   Differences from the source:
--   - encoding: SCF f : Θ → Z; f surjective → total f : (I → Z → Z → Prop) → Z used only on Θ; Set.SurjOn f Θ univ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: stochastic mechanism with finite strategy sets S_i (footnote 1) → strategy types S : I → Type u with ∀ i, Finite (S i), u an arbitrary universe; reason: Lean convention; every finite strategy set is in bijection with such a type, and implementability is invariant under relabelling strategies
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Theorem 2, p. 7

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Theorem 2** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Theorem 2, p. 7). In any cardinal implementation problem
`[Θ, Ω, f : Θ → Z]` such that `f` is surjective and `Θuna ∩ Θstrict ⊆ Θ ⊆ Θstrict`, `f` can be
UD-implemented by a stochastic mechanism if and only if `f` is dictatorial.

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite (`Fintype`), `|I| ≥ 2`, `|Z| ≥ 2`.
* A cardinal implementation problem `[Θ, Ω, f]` is `IsCardinalProblem Θ Ω` with `f` a total
  function whose values off `Θ` are never used; "`f` surjective" is `Set.SurjOn f Θ univ`.
* "A stochastic mechanism" in Sections 2–5 has finite strategy sets (footnote 1, p. 5): strategy
  types `S : I → Type u` with `∀ i, Finite (S i)`, in an arbitrary universe `u`.
* "`f` can be UD-implemented by a stochastic mechanism" is the existence of finite strategy types
  `S : I → Type u` and an outcome function `g` with `UDImplements Θ Ω f g`. Both directions are
  stated; the universe `u` is arbitrary (the statement is universe-polymorphic). The restriction
  to finite strategy sets is the paper's (footnote 1): Theorem 5 shows the "only if" direction
  fails for infinite-action mechanisms. -/
theorem theorem_2 {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z) :
    (∃ (S : I → Type u) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
        UDImplements Θ Ω f g) ↔ IsDictatorial Θ f := by sorry

end BorgersOpenQuestion
