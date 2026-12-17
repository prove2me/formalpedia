-- Prove2me | Theorems.hex_81.hex_09.Thm_BorgersOpenQuestion_lemma_2
-- name    : BorgersOpenQuestion.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:04:51.527489+00:00
-- url     : https://prove2.me/theorems/81091add-6fcf-501d-88fc-612727737283
-- title:
--   Lemma 2 — under UD-implementation, S^z_i ⊆ S^{z′}_i with z ≠ z′ forces S^z_i = S^{z′}_i = S_i
-- statement:
--   In a cardinal implementation problem $[\Theta,\Omega,f:\Theta\to Z]$ (finite agents $I$ with $|I|\ge2$, finite outcomes $Z$ with $|Z|\ge2$; $\Theta\subseteq\Theta^*$, $\Omega\subseteq\bigcup_{\theta\in\Theta}\Omega^{[\theta,\mathbb R]}$, $\Omega_\theta\ne\emptyset$ for every $\theta\in\Theta$) such that $f$ is surjective and $\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}\subseteq\Theta\subseteq\Theta^{\mathrm{strict}}$, if $f$ is UD-implemented by a stochastic mechanism $M=\langle S,g\rangle$ with finite strategy sets, then for every agent $i$ and outcomes $z,z'$: if $z\ne z'$ and $S^z_i\subseteq S^{z'}_i$, then $S^z_i=S^{z'}_i=S_i$.
--
--   Differences from the source:
--   - encoding: SCF f : Θ → Z; f surjective → total f : (I → Z → Z → Prop) → Z used only on Θ; Set.SurjOn f Θ univ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: stochastic mechanism with finite strategy sets S_i (footnote 1) → strategy types S : I → Type u with ∀ i, Finite (S i), u an arbitrary universe; reason: Lean convention; every finite strategy set is in bijection with such a type, and implementability is invariant under relabelling strategies
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Lemma 2, p. 8

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Lemma 2** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Lemma 2, p. 8). In a cardinal implementation problem
`[Θ, Ω, f : Θ → Z]` such that `f` is surjective and `Θuna ∩ Θstrict ⊆ Θ ⊆ Θstrict`, if `f` is
UD-implemented by a (finite-action) stochastic mechanism `M = ⟨S, g⟩`, then for every agent `i`
and outcomes `z, z'`: `z ≠ z'` and `S^z_i ⊆ S^{z'}_i` imply `S^z_i = S^{z'}_i = S_i`.

**Formalization Note.**
* Standing assumptions (p. 4): `I`, `Z` finite (`Fintype`), `|I| ≥ 2`, `|Z| ≥ 2`.
* A cardinal implementation problem `[Θ, Ω, f]` is `IsCardinalProblem Θ Ω` with `f` a total
  function whose values off `Θ` are never used; "`f` surjective" is `Set.SurjOn f Θ univ`.
* "A stochastic mechanism" in Sections 2–5 has finite strategy sets (footnote 1, p. 5): strategy
  types `S : I → Type u` with `∀ i, Finite (S i)`, in an arbitrary universe `u`.
* The chain `S^z_i = S^{z'}_i = S_i` is the conjunction `Sz g i z = Sz g i z' ∧ Sz g i z' = univ`. -/
theorem lemma_2 {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (himpl : UDImplements Θ Ω f g) :
    ∀ (i : I) (z z' : Z), z ≠ z' → Sz g i z ⊆ Sz g i z' →
      Sz g i z = Sz g i z' ∧ Sz g i z' = Set.univ := by sorry

end BorgersOpenQuestion
