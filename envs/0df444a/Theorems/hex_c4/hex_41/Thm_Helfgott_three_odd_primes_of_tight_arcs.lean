-- Prove2me | Theorems.hex_c4.hex_41.Thm_Helfgott_three_odd_primes_of_tight_arcs
-- name    : Helfgott.three_odd_primes_of_tight_arcs
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T05:06:07.397104+00:00
-- url     : https://prove2.me/theorems/c441e5ec-0ee4-4e07-95e5-88e055e7434d
-- title:
--   Three odd primes from tight whole-circle arc bounds
-- statement:
--   ## Three odd primes from tight whole-circle arc bounds
--
--   Fix an odd $N\ge 10^{27}$ and put $x=N/\left(2+\frac{9}{196\sqrt{2\pi}}\right)$, $\kappa=49$. Let $\mathfrak M=\mathfrak M(8,150000;x)$ be the major arcs and $\mathfrak m$ their complement in $\mathbb R/\mathbb Z$. Write $T_N(\alpha)=S_{\eta_+}(\alpha)^2S_{\eta_*}(\alpha)e(-N\alpha)$ for the ternary integrand.
--
--   Assume the two numerical arc bounds
--
--   1. **major arcs** — the real part of the major-arc integral dominates the weighted main term with the sharp constant $1.058259$:
--   $$\operatorname{Re}\int_{\mathfrak M}T_N(\alpha)\,\mathrm d\alpha\;\ge\;\frac{1058259}{100000}\cdot\frac{x^{2}}{\kappa};$$
--
--   2. **minor arcs** — the total minor-arc mass satisfies
--   $$\int_{\mathfrak m}\left|S_{\eta_+}(\alpha)\right|^{2}\left|S_{\eta_*}(\alpha)\right|\mathrm d\alpha\;\le\;\frac{100948}{100000}\cdot\frac{x^{2}}{\kappa}.$$
--
--   Then there exist odd primes $p,q,r$ with
--   $$N=p+q+r .$$
--
--   Indeed, the circle-method identity $\int_{\mathbb R/\mathbb Z}T_N(\alpha)\,\mathrm d\alpha=\sum_{n_1+n_2+n_3=N}\Lambda(n_1)\eta_+(n_1/x)\eta_+(n_2/x)\eta_*(n_3/x)$ converts the difference of the two bounds into a strictly positive weighted count
--   $$\sum_{n_1+n_2+n_3=N}\Lambda(n_1)\eta_+\!\left(\frac{n_1}{x}\right)\eta_+\!\left(\frac{n_2}{x}\right)\eta_*\!\left(\frac{n_3}{x}\right)\;>\;\frac{1}{5000}\,N^{2},$$
--   while the triples containing an entry that is not an odd prime carry weight at most $\tfrac{1}{5000}N^{2}$ in total. The two estimates are separated, so some triple must consist of odd primes only. This is the strategy of Helfgott's §7.1: the parity of the weights makes the non-prime contributions negligible, and the only inputs are the two numerical arc bounds above.
--
--   The lemma isolates the *arithmetic* step of the argument from the *analytic* inputs, so that the two arc bounds can be attacked and formalised independently.
--
--   **Formalization Note** The weighted count is over `tripleIndices N`, the bad triples over `badTripleIndices N`; the uniform pointwise bounds $\left|\eta_+\right|\le 1.079955$ and $\left|\eta_*\right|\le 1.414$ are the platform lemmas `Helfgott.etaPlus_abs_le` and `Helfgott.etaStar_abs_le`.
-- source:
--   Helfgott, arXiv:1312.7748v2, §7.1 (circle identity, weighted count) and eqs. (7.25), (7.48)–(7.50); the same assembly step as the platform lemma Helfgott.three_odd_primes_of_coarse_arc_error, but with the sharp major-arc constant 1.058259 of eq. (7.25) kept as an explicit hypothesis instead of being replaced by a coarse real-part bound.

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_b0.hex_51.Def_Helfgott_SingularSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set

namespace Helfgott

theorem three_odd_primes_of_tight_arcs (N : ℕ) (hN : 10^27 ≤ N) (hodd : Odd N)
    (hmajor : (1058259/1000000 : ℝ)*((goldbachScale N)^2/49) ≤
      (∫ α in majorArcs 8 150000 (goldbachScale N),
        ternaryIntegrand (goldbachScale N) N α ∂AddCircle.haarAddCircle).re)
    (hminor : minorArcMass (goldbachScale N) ≤
      (100948/100000 : ℝ)*((goldbachScale N)^2/49)) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ N = p+q+r := by sorry

end Helfgott
