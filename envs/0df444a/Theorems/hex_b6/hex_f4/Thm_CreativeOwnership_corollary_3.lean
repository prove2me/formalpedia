-- Prove2me | Theorems.hex_b6.hex_f4.Thm_CreativeOwnership_corollary_3
-- name    : CreativeOwnership.corollary_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:29.069637+00:00
-- url     : https://prove2.me/theorems/b6f45a9a-d3c8-5235-b97d-2927ef80d130
-- title:
--   Corollary 3 — Theorem 1 for collections of singleton works (corrected: $p^{\emptyset}_g(C) = g(C)$, $d\ge1$, finite volume)
-- statement:
--   Under the hypotheses of Theorem 1 ($d\ge1$; $g$ convex-valued, ULS and of finite volume on finite corpora; $X_i$ i.i.d. with a strictly positive density and uniform light tails), almost surely the following holds simultaneously for every sequence $(\mathcal A_n)$ of collections of singleton works, in particular for every fixed collection $\mathcal A$ of singleton works: $\mathrm{Vol}(p^{\mathcal A_n}_g(C_n))/\mathrm{Vol}(g(C_n))\to1$.
--
--   Differences from the source:
--   - correction: p^𝒜_g(C) := ⋂_{A∈𝒜} g(C∖A) (Definition 8, p. 24), so p^∅_g(C) = R^d → p^𝒜_g(C) := g(C) ∩ ⋂_{A∈𝒜} g(C∖A), so p^∅_g(C) = g(C); reason: same boundary convention as Definition 4 (prose on p. 12, proof on p. 32); identical for every nonempty 𝒜. The printed version is false for 𝒜 = ∅ (a subset of the singleton works): Vol(p^∅_g(C_n))/Vol(g(C_n)) = Vol(R^d)/Vol(g(C_n)) = ∞ ≠ 1
--   - correction: d unrestricted (R^d) → 1 ≤ d; reason: the polar coordinates and unit sphere of §4 presuppose d ≥ 1; at d = 0 the statement is false: R^0 is a point, every law has positive density and (vacuously, λ = 0, log 0 = 0) uniform light tails, C_n = {0}, and for g = g_conv p_g({0}) = conv{0} ∩ conv(∅) = ∅ while Vol(g({0})) = 1, so r_g(C_n) = 0 for every n ≥ 1
--   - correction: no condition on Vol(g(C_n)) (footnote 2 only notes Vol(g(C)) > 0 generically) → Vol(g(C)) < ∞ for every finite corpus C (hfin); reason: the ratio is undefined (∞/∞) when Vol(g(C_n)) = ∞. Counterexample to the unrestricted statement: g(C) = conv(C) if conv(C) has empty interior and g(C) = R^d otherwise is a convex-valued closure operator with g(tC) = t·g(C) for every real t (hence ULS with δ = ε); a.s. Vol(g(C_n)) = Vol(p_g(C_n)) = ∞ for n ≥ d + 2, so r_g(C_n) is ∞/∞ (0 in ℝ≥0∞) and does not tend to 1. Excluded cases: only generators that give some finite corpus infinite volume; g_conv, the box generator and every generator with bounded values on bounded corpora remain
--   - generalization: a fixed collection 𝒜 of singleton works; a.s. convergence for that 𝒜 → a.s., simultaneously for every sequence (𝒜_n) of collections of singleton works; reason: a constant sequence is a fixed collection, and 'a.s. for all' implies 'for each, a.s.'; it follows from the same sandwich p_g(C_n) ⊆ p^{𝒜_n}_g(C_n) ⊆ g(C_n)
--   - encoding: r_g(C) = Vol(p_g(C))/Vol(g(C)) with Vol Lebesgue measure → permissibleRatio in ℝ≥0∞ with volume (outer Lebesgue measure); reason: the value is the paper's whenever the paper's ratio is defined (0 < Vol(g(C)) < ∞); no measurability side condition is needed for an outer measure
--   - encoding: X_1, X_2, … and C_n = {X_1, …, X_n} → X 0, X 1, … and corpus X n ω = {X 0 ω, …, X (n−1) ω}; reason: re-indexing from 0; every index in the statement is shifted accordingly, so no instance changes
--   - encoding: i.i.d. X_i with a strictly positive density; uniform light tails (Definition 6: ‖X‖ has increasing hazard rate, conditional angular density ≥ c) → IsCreativeProcess (measurable, iIndepFun, IdentDistrib with X 0, law = volume.withDensity f with f > 0 everywhere) and HasUniformLightTails of the law: t ↦ log P(‖X‖ > t) concave on [0, ∞) and P(‖X‖ ≥ r, X/‖X‖ ∈ A) ≥ c·λ(A)·P(‖X‖ ≥ r) for every measurable A of the unit sphere, λ = volume.toSphere; reason: log-concavity of the survival function is the equivalent form of an increasing hazard rate given in footnote 4 (p. 36) and used in the proof; a lower bound c on the conditional density w.r.t. λ is equivalent to the measure inequality for all measurable A; a positive density has an everywhere positive version
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Corollary 3, p. 26 (PDF 26); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

open MeasureTheory Filter Topology

namespace CreativeOwnership

/-- Corollary 3 (arXiv:2602.12270v1, p. 26). Under the hypotheses of Theorem 1 (`d ≥ 1`; `g`
convex-valued, ULS, of finite volume on finite corpora; `X` the creative process with uniform light
tails), almost surely, for every sequence of collections `𝒜_n` each consisting of singleton works
(in particular for every fixed such collection `𝒜`), `Vol(p^{𝒜_n}_g(C_n)) / Vol(g(C_n)) → 1`. -/
theorem corollary_3 {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : IsULS g) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) :
    ∀ᵐ ω ∂P, ∀ 𝒜 : ℕ → Set (Set (Creation d)), (∀ n, ∀ A ∈ 𝒜 n, ∃ x, A = {x}) →
      Tendsto (fun n : ℕ => volume (protectedPermissibleSet g (𝒜 n) (corpus X n ω)) /
        volume (g (corpus X n ω))) atTop (𝓝 1) := by sorry

end CreativeOwnership
