-- Prove2me | Theorems.hex_70.hex_eb.Thm_ProperEqExtensive_lemma_4_5
-- name    : ProperEqExtensive.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:57.880652+00:00
-- url     : https://prove2.me/theorems/70eb70e3-8040-56e0-8414-5fcb06cd256b
-- title:
--   Lemma 4.5 — a vertex strictly below all of B_s has probability at most λ̄(s) (corrected: ε̂ ≤ 1/(2N²d))
-- statement:
--   In the context of the proof of Theorem 4.2 with $\hat\varepsilon\le1/(2N^2d)$ (in particular for $0<\varepsilon\le1$), for a pure strategy $s$: if $s\prec\min B_s$ (strictly worse than every element of $B_s$), then $\lambda(s)\le\min_{s^\sigma\in B_s}\lambda(s^\sigma)/(2Nd)=\bar\lambda(s)$.
--
--   Differences from the source:
--   - reading: s^σ, λ of the surrounding proof; "s ≺ min B_s" → hypothesis IsSec4Ctx; ⟨u,s⟩ < ⟨u,b⟩ for every b ∈ B_s; reason: min B_s is the common utility minimum, not a numeric minimum
--   - correction: the context ε > 0 of Theorem 4.2 → ε̂ ≤ 1/(2N²d) added; reason: the proof uses "ε̂ < 1/N" and "ε̂ ≤ 1/(2N²d)" (the second implies the first; both hold for ε ≤ 1); the printed lemma is false for ε = 100 (for example root decision a/b, two decision points below a, u = −1 on ae1, ae2, β(a) = 0.9, β(c·) = 0.6)
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 4.5, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 4.5, p. 12 (PDF 14), in the context of the proof of Theorem 4.2 with `ε̂ ≤ 1/(2N²d)` (the proof's condition;
corrected, false for `ε = 100`): if
the pure strategy `s` is strictly worse than every element of `B_s` (`s ≺ min B_s`), then
`λ(s) ≤ min_{s^σ ∈ B_s} λ(s^σ)/(2Nd) = λ̄(s)`. -/
theorem lemma_4_5 (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel)
    (hε1 : T.epsHat ε ≤ 1 / (2 * (T.nPure : ℝ) ^ 2 * T.m))
    (s : Fin T.m → ℝ) (hs : s ∈ T.pure) (hlt : ∀ b ∈ T.basisB sel s, ip u s < ip u b) :
    T.behav xs s ≤ T.lamBar xs sel s := by sorry

end ProperEqExtensive
