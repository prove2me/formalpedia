-- Prove2me | Theorems.hex_c0.hex_e9.Thm_PhyloCSP_rank_enum_invariant
-- name    : PhyloCSP.rank_enum_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:20.950554+00:00
-- url     : https://prove2.me/theorems/c0e93814-5f9c-5d40-a13d-dd210d14a803
-- title:
--   Ranks of an invariant random order do not depend on the enumeration
-- statement:
--   Let $<$ be a random linear order on the leaf set $\mathbb Z$ of the Fraïssé limit $\mathcal F$ whose distribution is invariant under $\mathrm{Aut}(\mathcal F)$. Let $\sim$ and $\prec$ be the associated equivalence relation (9) and strict preorder of Section 9.1. For an enumeration $z_1,z_2,\dots$ of $\mathbb Z$ and a leaf $x$, the rank of $x$ is defined in (11) through the averages
--   $$
--   r_n(x)=\frac{|\{i\le n : z_i\prec x\}|}{n}+\frac12\,\frac{|\{i\le n: z_i\sim x\}|}{n}.
--   $$
--
--   The rank does not depend on the enumeration. Precisely, let $(z_i)$ and $(z'_i)$ be two fixed enumerations of $\mathbb Z$ with averages $r_n(x)$ and $r'_n(x)$. Then almost surely, for every leaf $x$: if $r_n(x)\to c$ and $r'_n(x)\to c'$, then $c=c'$.
--
--   This is the statement on p.28 of the paper (proof of Lemma 9.4): "The same argument also shows that the limits are unchanged by any fixed change of enumeration". Combined with Lemma 9.4, it shows that the ranks $r(x)$ form an $\mathrm{Aut}(\mathcal F)$-invariant family. That family is exchangeable by Corollary 8.2, which yields the color distribution of Theorem 9.5.
--
--   **Formalization Note** Enumerations are bijections $\mathbb N\simeq\mathbb Z$ with $z_i = e(i-1)$, so $\{i\le n\}$ becomes $\{0,\dots,n-1\}$. The setting (measurable random order, strict total order realizations, invariance of the law) is the same as in the published Lemmas 9.2 and 9.4.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Section 9.2, proof of Lemma 9.4, p.28 ('the limits are unchanged by any fixed change of enumeration'), with eq. (11)

import Mathlib
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_22.hex_37.Def_PhyloCSP_RankRelations

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace PhyloCSP

open Classical in
theorem rank_enum_invariant {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt) (e e' : ℕ ≃ Z) :
    ∀ᵐ ω ∂P, ∀ (x : Z) (c c' : ℝ),
      Tendsto (fun n : ℕ =>
        ((((Finset.range n).filter (fun i => precRel (lt ω) (e i) x)).card : ℝ) +
          (((Finset.range n).filter (fun i => simRel (lt ω) (e i) x)).card : ℝ) / 2) / n)
        atTop (𝓝 c) →
      Tendsto (fun n : ℕ =>
        ((((Finset.range n).filter (fun i => precRel (lt ω) (e' i) x)).card : ℝ) +
          (((Finset.range n).filter (fun i => simRel (lt ω) (e' i) x)).card : ℝ) / 2) / n)
        atTop (𝓝 c') →
      c = c' := by sorry

end PhyloCSP
