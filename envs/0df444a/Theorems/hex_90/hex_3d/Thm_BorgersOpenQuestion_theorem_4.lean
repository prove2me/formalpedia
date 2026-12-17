-- Prove2me | Theorems.hex_90.hex_3d.Thm_BorgersOpenQuestion_theorem_4
-- name    : BorgersOpenQuestion.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:06:27.964396+00:00
-- url     : https://prove2.me/theorems/903dbdd7-57e4-55a4-9e01-15f110500e39
-- title:
--   Theorem 4 — UD∞-implementation by a finite stochastic mechanism when θ̄ ∈ Θ^{(i1,i2)-f(θ̄)} for two distinct agents
-- statement:
--   Let $I$ and $Z$ be finite. Consider any $\bar\theta\in\Theta^{\mathrm{strict}}$ and the ordinal implementation problem $(\bar\Theta=\{\bar\theta\}\cup[\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}],\ \Omega=\bigcup_{\theta\in\bar\Theta}\Omega^{[\theta,\mathbb R]},\ f:\bar\Theta\to Z)$ such that $f(\theta)$ is the agents' top-ranked outcome for every $\theta\in\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}}$. If there exist two distinct agents $i_1,i_2$ with $\bar\theta\in\Theta^{(i_1,i_2)\text{-}f(\bar\theta)}$, then some stochastic mechanism with finite strategy sets UD$^\infty$-implements $f$: $g[UD^\infty(M,u^\theta)]=\{f(\theta)\}$ for every $\theta\in\bar\Theta$ and every cardinal representation $u^\theta$ of $\theta$.
--
--   Differences from the source:
--   - encoding: standing |I| ≥ 2 and |Z| ≥ 2 (p. 4) → not binders; reason: both follow from the hypothesis (two distinct agents; two different lower contour sets of size |Z| − 1 force |Z| ≥ 2), so no instance changes
--   - encoding: stochastic mechanism with finite strategy sets (footnote 1) → ∃ S : I → Type w (the universe of Z) with ∀ i, Finite (S i), and g; reason: Lean convention; every finite strategy set has a copy in that universe
--   - encoding: SCF f : Θ → Z → total f : (I → Z → Z → Prop) → Z used only on Θ; reason: Lean convention; values of f off Θ never enter any definition, so every SCF on Θ is covered exactly
--   - encoding: opponent profiles s_{-i} ∈ S_{-i} → full profiles s with the i-th coordinate overwritten by Function.update; reason: Lean convention; the overwritten coordinate is irrelevant, so the same opponent profiles are quantified
--   - encoding: lotteries Δ(Z), outcome z identified with the degenerate lottery → points of stdSimplex ℝ Z; z ↦ dirac z = Pi.single z 1; reason: Lean convention; same probability vectors and same expected utilities
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Theorem 4, p. 16

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u

namespace BorgersOpenQuestion

/-- **Theorem 4** (Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Theorem 4, p. 16). Consider any `θ̄ ∈ Θstrict`. In any ordinal
implementation problem `(Θ̄ = {θ̄} ∪ [Θuna ∩ Θstrict], Ω = ∪_{θ∈Θ̄} Ω[θ, ℝ], f : Θ̄ → Z)` such that
`f(θ)` is the agents' top-ranked outcome for every `θ ∈ Θuna ∩ Θstrict`, `f` can be
UD∞-implemented by a stochastic mechanism if there exist two distinct agents `i1, i2 ∈ I` such that
`θ̄ ∈ Θ^{(i1,i2)-f(θ̄)}`.

**Formalization Note.**
* `I`, `Z` finite (p. 4); the standing `|I| ≥ 2`, `|Z| ≥ 2` follow from the hypothesis (two
  distinct agents; two different lower contour sets of size `|Z| − 1`), so they are not binders.
* `θ̄` is `θbar ∈ strictDomain I Z`; `f` is a total function used on `Θ̄` only; "`f(θ)` is the
  agents' top-ranked outcome" is `∀ i z, θ i (f θ) z` for `θ ∈ Θuna ∩ Θstrict`. `f(θ̄)` is
  constrained only by `θ̄ ∈ ThetaPair i1 i2 (f θ̄)` (`Θ^{(i1,i2)-f(θ̄)}`, p. 16).
* The problem is ordinal: `Ω = repUnion Θ̄` (every cardinal representation of every state of `Θ̄`);
  `Ω_θ ≠ ∅` holds automatically, so no problem hypothesis is needed.
* "By a stochastic mechanism" means finite strategy sets (footnote 1, p. 5): the conclusion is the
  existence of strategy types `S : I → Type w` (the universe of `Z`) with `∀ i, Finite (S i)` and
  an outcome function `g` with `UDInfImplements`. -/
theorem theorem_4.{w} {I : Type*} {Z : Type w} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (θbar : I → Z → Z → Prop) (hθbar : θbar ∈ strictDomain I Z)
    (f : (I → Z → Z → Prop) → Z)
    (hf : ∀ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ (i : I) (z : Z), θ i (f θ) z)
    (hpair : ∃ i1 i2 : I, i1 ≠ i2 ∧ θbar ∈ ThetaPair i1 i2 (f θbar)) :
    ∃ (S : I → Type w) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
      UDInfImplements ({θbar} ∪ (unaDomain I Z ∩ strictDomain I Z))
        (repUnion ({θbar} ∪ (unaDomain I Z ∩ strictDomain I Z))) f g := by sorry

end BorgersOpenQuestion
