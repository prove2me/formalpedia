-- Prove2me | Theorems.hex_b8.hex_fc.Thm_CreativeOwnership_theorem_1_v2
-- name    : CreativeOwnership.theorem_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:05:00.563901+00:00
-- url     : https://prove2.me/theorems/b8fc75b1-ef76-5bb7-a360-78c998c57e59
-- title:
--   Theorem 1 — the permissible ratio tends to one under uniform light tails (corrected: $d\ge1$, finite volume on finite corpora, ULS with $\delta\in(0,1)$)
-- statement:
--   Let $d\ge1$ and let $g$ be a convex-valued, uniformly lower semicontinuous generator on $\mathbb R^d$ (with $\delta\in(0,1)$ in Definition 7: for every $\varepsilon\in(0,1)$ there is $\delta\in(0,1)$ such that $(1-\varepsilon)g(C)\subseteq g((1-\delta)C)$ whenever $0\in C$) such that $\mathrm{Vol}(g(C))<\infty$ for every finite corpus $C$. Let $X_1, X_2,\dots$ be i.i.d. random vectors of $\mathbb R^d$ whose law has a strictly positive density and uniform light tails, and $C_n = \{X_1,\dots,X_n\}$. Then almost surely $r_g(C_n) = \mathrm{Vol}(p_g(C_n))/\mathrm{Vol}(g(C_n)) \to 1$.
--
--   Differences from the source:
--   - correction: d unrestricted (R^d) → 1 ≤ d; reason: the polar coordinates and unit sphere of §4 presuppose d ≥ 1; at d = 0 the statement is false: R^0 is a point, every law has positive density and (vacuously, λ = 0, log 0 = 0) uniform light tails, C_n = {0}, and for g = g_conv p_g({0}) = conv{0} ∩ conv(∅) = ∅ while Vol(g({0})) = 1, so r_g(C_n) = 0 for every n ≥ 1
--   - correction: no condition on Vol(g(C_n)) (footnote 2 only notes Vol(g(C)) > 0 generically) → Vol(g(C)) < ∞ for every finite corpus C (hfin); reason: the ratio is undefined (∞/∞) when Vol(g(C_n)) = ∞. Counterexample to the unrestricted statement: g(C) = conv(C) if conv(C) has empty interior and g(C) = R^d otherwise is a convex-valued closure operator with g(tC) = t·g(C) for every real t (hence ULS with δ = ε); a.s. Vol(g(C_n)) = Vol(p_g(C_n)) = ∞ for n ≥ d + 2, so r_g(C_n) is ∞/∞ (0 in ℝ≥0∞) and does not tend to 1. Excluded cases: only generators that give some finite corpus infinite volume; g_conv, the box generator and every generator with bounded values on bounded corpora remain
--   - encoding: p_g(C) := ⋂_{c∈C} g(C∖{c}) (Definition 4, p. 12) → p_g(C) := g(C) ∩ ⋂_{c∈C} g(C∖{c}); reason: the two agree on every nonempty corpus, and this statement only evaluates p_g on nonempty corpora (or only at n = 0, which does not affect a limit)
--   - encoding: r_g(C) = Vol(p_g(C))/Vol(g(C)) with Vol Lebesgue measure → permissibleRatio in ℝ≥0∞ with volume (outer Lebesgue measure); reason: the value is the paper's whenever the paper's ratio is defined (0 < Vol(g(C)) < ∞); no measurability side condition is needed for an outer measure
--   - encoding: X_1, X_2, … and C_n = {X_1, …, X_n} → X 0, X 1, … and corpus X n ω = {X 0 ω, …, X (n−1) ω}; reason: re-indexing from 0; every index in the statement is shifted accordingly, so no instance changes
--   - encoding: i.i.d. X_i with a strictly positive density; uniform light tails (Definition 6: ‖X‖ has increasing hazard rate, conditional angular density ≥ c) → IsCreativeProcess (measurable, iIndepFun, IdentDistrib with X 0, law = volume.withDensity f with f > 0 everywhere) and HasUniformLightTails of the law: t ↦ log P(‖X‖ > t) concave on [0, ∞) and P(‖X‖ ≥ r, X/‖X‖ ∈ A) ≥ c·λ(A)·P(‖X‖ ≥ r) for every measurable A of the unit sphere, λ = volume.toSphere; reason: log-concavity of the survival function is the equivalent form of an increasing hazard rate given in footnote 4 (p. 36) and used in the proof; a lower bound c on the conditional density w.r.t. λ is equivalent to the measure inequality for all measurable A; a positive density has an everywhere positive version
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
--   - correction: Definition 7 (ULS) as printed, "for every $\varepsilon>0$ there is $\delta>0$" → for every $\varepsilon\in(0,1)$ there is $\delta\in(0,1)$ with $(1-\varepsilon)g(C)\subseteq g((1-\delta)C)$ for all $C\ni0$; reason: the printed definition allows $\delta>1$, for which $(1-\delta)C$ is a reflected dilation. On $\mathbb R$ the generator $g(C)$ = smallest closed ball of dyadic radius about $0$ containing $C$ then is ULS (take $\delta=1+2^m$), convex-valued and of finite volume on finite corpora, and for i.i.d. Laplace draws $r_g(C_n)\le1/2$ each time the corpus crosses a dyadic radius, so $r_g(C_n)\not\to1$ almost surely. The proof (p. 35) uses ULS as a statement about slight contractions, and positive homogeneity, the paper's sufficient condition, gives $\delta=\varepsilon\in(0,1)$
--
--   **Formalization Note.** This statement supersedes `CreativeOwnership.theorem_1`, which used Definition 7 as printed and was disproved. It has not been proved.
-- source:
--   arXiv:2602.12270v1, Theorem 1, p. 22 (PDF 22); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio

open MeasureTheory Filter Topology

namespace CreativeOwnership

open scoped Pointwise

/-- Theorem 1 (arXiv:2602.12270v1, p. 22). Let `d ≥ 1` and let `g` be a convex-valued, uniformly
lower semicontinuous generator on `ℝ^d` that assigns finite volume to every finite corpus. Let
`X 0, X 1, …` (the paper's `X_1, X_2, …`) be i.i.d. random vectors of `ℝ^d` whose law has a strictly
positive density and uniform light tails, and `C_n = {X_1, …, X_n}`. Then almost surely the
permissible ratio `r_g(C_n) = Vol(p_g(C_n)) / Vol(g(C_n))` tends to `1`.

Corrected version: uniform lower semicontinuity is required with contraction factors, i.e. for
every `ε ∈ (0, 1)` some `δ ∈ (0, 1)` works in Definition 7 (`huls`). Definition 7 as printed allows
`δ > 1`, a negative dilation; the smallest-dyadic-ball generator on `ℝ` is then ULS and, with a
Laplace law, has `r_g(C_n) ≤ 1/2` infinitely often. -/
theorem theorem_1_v2 {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ C : Set (Creation d), (0 : Creation d) ∈ C →
      (1 - ε) • g C ⊆ g ((1 - δ) • C)) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => permissibleRatio g (corpus X n ω)) atTop (𝓝 1) := by sorry

end CreativeOwnership
