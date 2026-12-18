-- Prove2me | Theorems.hex_8b.hex_31.Thm_ProperEqExtensive_lemma_4_6
-- name    : ProperEqExtensive.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:47.365731+00:00
-- url     : https://prove2.me/theorems/8b31b88c-ff81-5fff-8b27-650756e97a85
-- title:
--   Lemma 4.6 — λ* satisfies the ε-proper condition on S* for every choice of α (corrected: λ* on both sides, ε ≤ 1)
-- statement:
--   In the context of the proof of Theorem 4.2 with $0<\varepsilon\le1$, for any coefficients $c(s,\cdot)$ representing each pure $s$ affinely over $B_s$ with $|c|\le d$ (Lemma 4.4), and any masses $|\alpha(s)|\le\bar\lambda(s)$, the adjusted distribution $\lambda^*$ satisfies: for $s,s'\in S^*$ with $s\prec s'$, $\lambda^*(s)\le\varepsilon\lambda^*(s')$.
--
--   Differences from the source:
--   - correction: "if s ≺ s′ then λ(s) ≤ ε · λ(s′)" → λ*(s) ≤ ε · λ*(s′); reason: the lemma names λ* and its proof bounds λ*(s); λ is a notation typo
--   - correction: the context ε > 0 of Theorem 4.2 → ε ≤ 1 added; reason: the proof needs ε̂ ≤ ε/(8N²d), i.e. ε^N ≤ 1; the printed lemma is false for ε = 100 (in Theorem 4.2's two-action example with x* = (1, 10⁻⁴, 1 − 10⁻⁴), S* = S and λ* = λ)
--   - generalization: the coefficients c(s,σ) of Lemma 4.4 → any coefficients with Lemma 4.4's three properties; reason: the source's c is one such choice
--   - reading: x*, λ, s^σ, B_s, S*, λ̄, λ* of the surrounding proof → hypothesis IsSec4Ctx and the definitions basisB, lamBar, sStar, lamStar; reason: local context of the proof of Theorem 4.2
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 4.6, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 4.6, p. 12 (PDF 14), in the context of the proof of Theorem 4.2 with `ε ≤ 1` (corrected domain of Theorem 4.2)
(corrected notation: `λ*` on both sides): for affine coefficients `c` as in Lemma 4.4 and every
choice of masses `|α(s)| ≤ λ̄(s)`, the adjusted distribution `λ*` satisfies the `ε`-proper
condition on `S*`: for `s, s' ∈ S*`, `s ≺ s'` implies `λ*(s) ≤ ε · λ*(s')`. -/
theorem lemma_4_6 (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel) (hε1 : ε ≤ 1)
    (c : (Fin T.m → ℝ) → (Fin T.m → ℝ) → ℝ) (hc : ∀ s ∈ T.pure, T.IsAffineRep sel s (c s))
    (α : (Fin T.m → ℝ) → ℝ) (hα : ∀ s, |α s| ≤ T.lamBar xs sel s) :
    ∀ s ∈ T.sStar xs sel, ∀ s' ∈ T.sStar xs sel, ip u s < ip u s' →
      T.lamStar xs sel c α s ≤ ε * T.lamStar xs sel c α s' := by sorry

end ProperEqExtensive
