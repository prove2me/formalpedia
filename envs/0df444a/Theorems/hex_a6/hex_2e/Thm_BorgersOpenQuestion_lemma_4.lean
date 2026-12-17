-- Prove2me | Theorems.hex_a6.hex_2e.Thm_BorgersOpenQuestion_lemma_4
-- name    : BorgersOpenQuestion.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:41.209492+00:00
-- url     : https://prove2.me/theorems/a62e1466-ce4f-5fd2-8577-0ba68bc9ae7e
-- title:
--   Lemma 4 — with two outcomes, a non-dictator has a strategy in every S^z_i
-- statement:
--   Suppose $|Z|=2$ (finite agents $I$, $|I|\ge2$). In any cardinal implementation problem $[\Theta,\Omega,f:\Theta\to Z]$ ($\Theta\subseteq\Theta^*$, weak orders allowed; $\Omega\subseteq\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$; $\Omega_\theta\ne\emptyset$ for $\theta\in\Theta$) such that $f$ is surjective, if $f$ is UD$^\infty$-implemented by a stochastic mechanism $M=\langle S,g\rangle$ with finite strategy sets and agent $i$ is not a dictator, then $\bigcap_{z\in Z}S^z_i\ne\emptyset$.
--
--   Differences from the source:
--   - encoding: SCF f : Θ → Z; f surjective → total f : (I → Z → Z → Prop) → Z used only on Θ; Set.SurjOn f Θ univ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: stochastic mechanism with finite strategy sets S_i (footnote 1) → strategy types S : I → Type u with ∀ i, Finite (S i), u an arbitrary universe; reason: Lean convention; every finite strategy set is in bijection with such a type, and implementability is invariant under relabelling strategies
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Lemma 4, p. 12

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Lemma 4** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Lemma 4, p. 12). Suppose `|Z| = 2`. In any cardinal implementation
problem `[Θ, Ω, f : Θ → Z]` such that `f` is surjective, if `f` is UD∞-implemented by a
(finite-action) stochastic mechanism `M = ⟨S, g⟩` and agent `i ∈ I` is not a dictator, then
`⋂_{z∈Z} S^z_i ≠ ∅`.

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite, `|I| ≥ 2`; `|Z| = 2` is the lemma's hypothesis.
* As printed, there is no domain condition: `Θ` is any subset of `Θ*` (weak orders allowed) with
  `IsCardinalProblem Θ Ω`; `f` is a total function used on `Θ` only, surjective onto `Z` from `Θ`.
* Finite strategy sets (footnote 1, p. 5): `S : I → Type u` with `∀ i, Finite (S i)`.
* "Not a dictator" is `¬ IsDictator Θ f i` (p. 6, strict top at every `θ ∈ Θ`). -/
theorem lemma_4 {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ2 : Fintype.card Z = 2)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (himpl : UDInfImplements Θ Ω f g) (i : I) (hi : ¬ IsDictator Θ f i) :
    (⋂ z : Z, Sz g i z).Nonempty := by sorry

end BorgersOpenQuestion
