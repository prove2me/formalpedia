-- Prove2me | Theorems.hex_99.hex_26.Thm_Helfgott_weighted_count_gap_of_tight_arcs
-- name    : Helfgott.weighted_count_gap_of_tight_arcs
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T05:11:59.293092+00:00
-- url     : https://prove2.me/theorems/9926dc47-f711-5222-9504-c8a8ae16f449
-- title:
--   Positive weighted count of prime triples from two arc bounds
-- statement:
--   ## Positive weighted count of prime triples from two arc bounds
--
--   Fix $N\ge1$, put $x=N/\left(2+\frac{9}{196\sqrt{2\pi}}\right)$ and $\kappa=49$, and let $\eta_+,\eta_*$ be the two smoothings of the circle-method proof of the ternary Goldbach conjecture, with $\Lambda$ the von Mangoldt function. Write
--   $$S_{\eta}(\alpha)=\sum_{n\ge1}\Lambda(n)\eta\!\left(\frac{n}{x}\right)e(n\alpha),\qquad T_N(\alpha)=S_{\eta_+}(\alpha)^{2}S_{\eta_*}(\alpha)e(-N\alpha),$$
--   and call $\mathfrak M=\mathfrak M(8,150000;x)$ the major arcs, $\mathfrak m$ their complement.
--
--   Assume
--
--   1. the sharp major-arc lower bound
--   $$\operatorname{Re}\int_{\mathfrak M}T_N(\alpha)\,\mathrm d\alpha\ \ge\ \frac{1058259}{100000}\cdot\frac{x^{2}}{\kappa};$$
--   2. the total minor-arc mass bound, in the book normalisation of arXiv:1501.05438,
--   $$\int_{\mathfrak m}\left|S_{\eta_+}\right|^{2}\left|S_{\eta_*}\right|\mathrm d\alpha\ \le\ \frac{100948}{100000}\cdot\frac{x^{2}}{\kappa}.$$
--
--   Then the weighted sum over triples of positive integers summing to $N$ satisfies
--   $$\sum_{n_1+n_2+n_3=N}\Lambda(n_1)\eta_+\!\left(\frac{n_1}{x}\right)\eta_+\!\left(\frac{n_2}{x}\right)\eta_*\!\left(\frac{n_3}{x}\right)\;>\;\frac{1}{5000}\,N^{2}.$$
--
--   The mechanism is the standard one: the circle identity turns the whole-circle integral of $T_N$ into that weighted sum, the minor-arc piece is controlled in absolute value by the minor-arc mass, and the two constants leave a margin of about $4\times10^{-5}N^{2}$ because $x^{2}/49\ge N^{2}/202$. The threshold $\frac{1}{5000}N^{2}$ is exactly the total mass that the triples containing an entry which is not an odd prime are known to carry, so this estimate is precisely what is needed to force the existence of an odd-prime triple.
--
--   The lemma is the pure bookkeeping interface between the analytic arc estimates and the arithmetic conclusion: it contains no number-theoretic input beyond the counting identity, and can be reused with any pair of arc bounds whose constants satisfy the same margin.
--
--   **Formalization Note** $x$ is `goldbachScale N`; $\mathfrak m$ is `(majorArcs 8 150000 x)ᶜ` on `AddCircle (1 : ℝ)`; the counting identity is the platform lemma `Helfgott.etaPlus_etaStar_counting`, and the margin uses $\rho_0=2+\frac{9}{196\sqrt{2\pi}}\le\frac{203}{100}$.
-- source:
--   Helfgott, arXiv:1312.7748v2, eqs. (7.25), (7.48)–(7.50) and (1.3) (circle identity and weighted count); minor-arc constant taken from arXiv:1501.05438, eq. (14.49). Numerically this is the same gap argument as the platform lemma Helfgott.weighted_count_lower_of_numerical_arcs, but with the sharp major-arc constant 1.058259 kept and the minor-arc constant relaxed from 0.97392 to 1.00948, which is the value produced by the book normalisation.

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open scoped BigOperators

namespace Helfgott

theorem weighted_count_gap_of_tight_arcs (N : ℕ) (hN : 0 < N)
    (hmajor : (1058259/1000000 : ℝ)*((goldbachScale N)^2/49) ≤
      (∫ α in majorArcs 8 150000 (goldbachScale N),
        ternaryIntegrand (goldbachScale N) N α ∂AddCircle.haarAddCircle).re)
    (hminor : minorArcMass (goldbachScale N) ≤
      (100948/100000 : ℝ)*((goldbachScale N)^2/49)) :
    (1/5000 : ℝ)*(N : ℝ)^2 <
      ∑ t ∈ tripleIndices N,
        weightedTripleTerm (fun n => etaPlus ((n : ℝ)/(goldbachScale N)))
          (fun n => etaStar ((n : ℝ)/(goldbachScale N))) t := by sorry

end Helfgott
