-- Prove2me | Theorems.hex_da.hex_22.Thm_ChanTomoPT_theorem_6_2
-- name    : ChanTomoPT.theorem_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:16.391164+00:00
-- url     : https://prove2.me/theorems/da22aec5-b02b-5d16-ad31-f480a8b51351
-- title:
--   Theorem 6.2 (corrected: d2 ≥ 2, r replaced by min{r, ⌊d1d2/2⌋}) — away-from-boundary lower bound c⁶rd1d2/(10¹⁶ε²) for error c^{3/2}ε/25600
-- statement:
--   Let $c\in(0,1]$ and $d_1,d_2,r$ positive integers with $d_2\ge2$ and $(1+c)d_1\le rd_2$, and put $r'=\min\{r,\lfloor d_1d_2/2\rfloor\}$ (so $r'=r$ under the standing assumption (55) $r\le d_1d_2/2$ of Section 5). Suppose $\varepsilon\le c^{3/2}/25600$ and $r'd_1d_2\ge2\cdot10^{30}/c^{10}$. Then tomography of an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ to within Choi trace norm or diamond norm error $\frac{c^{3/2}}{25600}\varepsilon$ with probability at least $2/3$ uses at least $\frac{c^6}{10^{16}}\cdot\frac{r'd_1d_2}{\varepsilon^2}$ queries.
--
--   Differences from the source:
--   - correction: positive integers d2 → d2 ≥ 2; reason: for d2 = 1 the class QChan^r_{d1,1} is the single channel ρ ↦ tr ρ, learned with 0 queries, while every instance with r ≥ (1+c)d1 and r d1 ≥ 2·10³⁰/c¹⁰ satisfies the printed hypotheses with a positive bound (the proof itself says "d2 = 1 is trivial", p. 64)
--   - correction: r in the threshold and the bound, for every r → r′ = min{r, ⌊d1d2/2⌋}; reason: the printed bound is false for r ≫ d1 d2 (d1 = d2 = 2, c = 1, fixed ε, r → ∞: QChan^r_{2,2} = QChan^4_{2,2} for r ≥ 4, so Theorem 3.4 bounds the query complexity by a constant times 16/ε², while c⁶·4r/(10¹⁶ε²) → ∞); the proof (Theorems 5.4, 5.10, 5.16) assumes (55) r ≤ d1d2/2, where r′ = r and the statement is verbatim; for larger r the remark under (55) (p. 37) gives the bound at r′ because QChan^{r′} ⊆ QChan^r
--   - encoding: tomography algorithm using n queries → SeqTomography: any sequential tester (Definition 2.11, arbitrary outcome type) with arbitrary linear maps as estimates; reason: covers every adaptive coherent algorithm, as the page does
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 6.2, p. 64

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 6.2** (corrected: `d2 ≥ 2`, and `r` replaced by `r′ = min{r, ⌊d1 d2/2⌋}`;
arXiv:2604.17369v2, Theorem 6.2, p. 64). Let `c ∈ (0, 1]` and `d1, d2, r` positive integers with
`(1 + c) d1 ≤ r d2`. Suppose `ε ≤ c^{3/2}/25600` and `r d1 d2 ≥ 2 · 10³⁰ / c¹⁰`. Then tomography of
an unknown channel `E ∈ QChan^r_{d1,d2}` to within Choi trace norm or diamond norm error
`c^{3/2} ε / 25600` with probability at least `2/3` uses at least `c⁶ r d1 d2 / (10¹⁶ ε²)` queries
to `E`.

Correction. Under the standing assumption (55) `r ≤ d1 d2 / 2` of Section 5, on which the proof
rests, `r′ = r` and this is the printed statement verbatim. For `r > d1 d2 / 2` the statement uses
`r′ = ⌊d1 d2/2⌋` in place of `r` in the threshold and in the bound, which is what the remark under
(55) (p. 37: a larger Kraus rank only makes tomography harder) supports; the printed bound in `r`
is false for `r ≫ d1 d2`, since `QChan^r_{d1,d2}` stops growing at `r = d1 d2`. The case `d2 = 1`
(the class is the single channel `ρ ↦ tr ρ`) is excluded. Tomography is by any sequential tester
(Definition 2.11) with arbitrary estimates; both norms are stated. -/
theorem theorem_6_2 (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (d1 d2 r : ℕ) (hd2 : 2 ≤ d2)
    (hτ : (1 + c) * d1 ≤ ((r * d2 : ℕ) : ℝ)) (ε : ℝ) (hε : ε ≤ c ^ (3 / 2 : ℝ) / 25600)
    (hN : 2 * 10 ^ 30 / c ^ 10 ≤ ((min r (d1 * d2 / 2) : ℕ) : ℝ) * d1 * d2) :
    (∀ n : ℕ, SeqTomography (QChan r d1 d2) (fun F E => choiDist F E) (c ^ (3 / 2 : ℝ) / 25600 * ε) n →
      c ^ 6 / 10 ^ 16 * (((min r (d1 * d2 / 2) : ℕ) : ℝ) * d1 * d2 / ε ^ 2) ≤ n) ∧
    (∀ n : ℕ, SeqTomography (QChan r d1 d2) (fun F E => diamondDist F E) (c ^ (3 / 2 : ℝ) / 25600 * ε) n →
      c ^ 6 / 10 ^ 16 * (((min r (d1 * d2 / 2) : ℕ) : ℝ) * d1 * d2 / ε ^ 2) ≤ n) := by sorry

end ChanTomoPT
