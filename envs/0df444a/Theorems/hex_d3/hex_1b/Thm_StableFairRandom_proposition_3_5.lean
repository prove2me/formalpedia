-- Prove2me | Theorems.hex_d3.hex_1b.Thm_StableFairRandom_proposition_3_5
-- name    : StableFairRandom.proposition_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:48.192974+00:00
-- url     : https://prove2.me/theorems/d31bbe3f-5f4a-59b2-a6d6-d041607ac554
-- title:
--   Proposition 3.5 — C(x) has a unique Lorenz-dominant element, the lexicographic maximizer and the unique d-minimizer
-- statement:
--   Let $g:\mathbb Z^A\to\mathbb R\cup\{-\infty\}$ be M♮-concave with $0\in\mathrm{dom}(g)\subseteq\{0,1,\dots,q\}^A$, and $C(x)=\arg\max\{\bar g(y): y\le x, y\in\mathrm{dom}\,\bar g\}$. For every $x\in\mathbb R^A_+$, $C(x)$ contains a unique Lorenz-dominant fractional bundle $\widetilde C(x)$. This bundle uniquely maximizes $y^{\uparrow}$ in lexicographic order over $y\in C(x)$, and it uniquely minimizes $d(y)=\sum_a(q-y_a)^2$ over $y\in C(x)$; thus $\{\widetilde C(x)\}=\arg\min\{d(y): y\in C(x)\}$.
--
--   Differences from the source:
--   - encoding: $\widetilde C(x)$, 'the' Lorenz-dominant element of $C(x)$ → `inducedChoice g x`, a `Classical.choose` among Lorenz-dominant elements (0 if none); the theorem asserts unique existence and that `inducedChoice g x` is it; reason: the paper names the element after proving it is unique; this theorem is that proof obligation, not an assumption
--   - encoding: $y^{\uparrow}$ maximal in lexicographic order, uniquely → every $y\in C(x)$ other than $\widetilde C(x)$ has `List.Lex (· < ·) (sortUp y) (sortUp (C̃ x))`; reason: sorted coordinate lists of equal length compared lexicographically
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Proposition 3.5, p. 10

import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak

namespace StableFairRandom

open ConstrainedTrading

/-- **Proposition 3.5** (Imamura and Kawase, arXiv:2606.18574v2, Proposition 3.5, p. 10). Let
`g : ℤ^A → ℝ ∪ {−∞}` be M♮-concave with `0 ∈ dom(g) ⊆ {0,1,…,q}^A` (Section 3.2). For every
`x ∈ ℝ^A_+`, `C(x) = argmax {ḡ(y) : y ≤ x, y ∈ dom ḡ}` contains a unique Lorenz-dominant
fractional bundle `C̃(x)`; it uniquely maximizes `y↑` in lexicographic order over `y ∈ C(x)`,
and it uniquely minimizes `d(y) = Σ_a (q − y_a)²` over `y ∈ C(x)`, so
`{C̃(x)} = argmin {d(y) : y ∈ C(x)}`.

**Formalization Note.** `C(x)` is `fracChoice g x`, `C̃` is `inducedChoice g` (the
Lorenz-dominant element, selected by choice), `y↑` is `sortUp y`, the lexicographic order is
`List.Lex (· < ·)` on the sorted lists (both of length `|A|`), `d` is `tieD q`. "Uniquely
maximizes" is: every other `y ∈ C(x)` has `y↑` lexicographically smaller. -/
theorem proposition_3_5 {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (g : (A → ℤ) → WithBot ℝ) (hg : MNatConcave g) (h0 : g 0 ≠ ⊥) (hdom : DomInBox q g)
    (x : A → ℝ) (hx : 0 ≤ x) :
    (∃! b, IsLorenzDominantIn (fracChoice g x) b) ∧
    IsLorenzDominantIn (fracChoice g x) (inducedChoice g x) ∧
    (∀ y ∈ fracChoice g x, y ≠ inducedChoice g x →
      List.Lex (· < ·) (sortUp y) (sortUp (inducedChoice g x))) ∧
    (∀ y ∈ fracChoice g x, y ≠ inducedChoice g x →
      tieD q (inducedChoice g x) < tieD q y) := by sorry

end StableFairRandom
