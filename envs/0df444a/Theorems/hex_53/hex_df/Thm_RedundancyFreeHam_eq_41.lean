-- Prove2me | Theorems.hex_53.hex_df.Thm_RedundancyFreeHam_eq_41
-- name    : RedundancyFreeHam.eq_41
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:39.382491+00:00
-- url     : https://prove2.me/theorems/53df583b-637b-5c0d-aff7-593c0e399975
-- title:
--   Eqs. (39)–(41): commuting lower bound $\log Z_{n,G}\ge Nb^2/2+K\,\mathrm{MAXCUT}(G)-N(b^4/12n+t^4/8n)$
-- statement:
--   Let $n=4^s\ge16$, let $t\le b$ be positive integers, $K=t^2/2$, and let $G$ be a cubic graph on $N$ vertices, with admissible field elements and orientation defining $H_G$ and $Z_{n,G}$ at $\beta=b/\sqrt n$. Then
--
--   $$\log Z_{n,G}\ge nN\log\cosh\Bigl(\frac b{\sqrt n}\Bigr)+n\log\cosh\Bigl(\frac t{\sqrt n}\Bigr)\mathrm{MAXCUT}(G)\qquad(39)$$
--
--   and
--
--   $$\log Z_{n,G}\ge\frac{Nb^2}2+K\,\mathrm{MAXCUT}(G)-N\Bigl(\frac{b^4}{12n}+\frac{t^4}{8n}\Bigr)\qquad(41).$$
--
--   This is the lower half of the two-sided estimate (53) that turns the gap of MAXCUT into a gap of $\log Z_{n,G}$.
--
--   Differences from the source:
--   - generalization: a proper 4-colouring of G with a distinct nonzero field element per colour → any nonzero field elements α_v with α_u ≠ α_v on adjacent vertices (any number of distinct values); reason: Appendix C (p. 35) uses only that adjacent blocks carry different nonzero elements (α_u + α_v ≠ 0); every 4-colouring assignment is such a choice
-- source:
--   arXiv:2610.03697v1, Eq. (41) (Section IV F 2, commuting lower bound), p. 14 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eqs. (39)-(41), p. 14)

import Mathlib
import Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass

namespace RedundancyFreeHam

/-- **Commuting lower bound** (arXiv:2610.03697v1, Eqs. (39)–(41), p. 14). Let `n = 4^s ≥ 16`,
`t ≤ b` positive integers, `K = t²/2`, `G` a cubic graph on `N` vertices with admissible field
elements `α` and orientation `ori`. Then
`log Z_{n,G} ≥ nN log cosh(b/√n) + n log cosh(t/√n) MAXCUT(G)` (39) and
`log Z_{n,G} ≥ Nb²/2 + K MAXCUT(G) − N(b⁴/(12n) + t⁴/(8n))` (41). -/
theorem eq_41 (s t b : ℕ) (hs : 16 ≤ 4 ^ s) (ht : 0 < t) (htb : t ≤ b) (N : ℕ)
    (G : SimpleGraph (Fin N)) (α : Fin N → GF s) (ori : Fin N → Fin N → Bool)
    (hG : IsCubic G) (hadm : GlassAdmissible G α ori) :
    (4 : ℝ) ^ s * N * Real.log (Real.cosh (b / Real.sqrt ((4 : ℝ) ^ s))) +
        (4 : ℝ) ^ s * Real.log (Real.cosh (t / Real.sqrt ((4 : ℝ) ^ s))) * maxCut G ≤
      Real.log (glassZ s t b G α ori) ∧
    (N : ℝ) * (b : ℝ) ^ 2 / 2 + (t : ℝ) ^ 2 / 2 * maxCut G -
        N * ((b : ℝ) ^ 4 / (12 * (4 : ℝ) ^ s) + (t : ℝ) ^ 4 / (8 * (4 : ℝ) ^ s)) ≤
      Real.log (glassZ s t b G α ori) := by sorry

end RedundancyFreeHam
