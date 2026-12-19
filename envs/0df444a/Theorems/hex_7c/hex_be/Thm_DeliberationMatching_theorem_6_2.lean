-- Prove2me | Theorems.hex_7c.hex_be.Thm_DeliberationMatching_theorem_6_2
-- name    : DeliberationMatching.theorem_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:03:04.675382+00:00
-- url     : https://prove2.me/theorems/7cbea511-9761-59f4-90c1-f449245e365e
-- title:
--   Theorem 6.2 — $T=O(\varepsilon^{-2}\log(m/\delta))$ samples per pair estimate every $f(AB)$ within $\varepsilon$ w.p. $\ge1-\delta$
-- statement:
--   There is an absolute constant $c>0$ such that for every finite electorate $V$ ($n=|V|$) and candidate set $C$ ($m=|C|$), every consistent pseudometric, all $\varepsilon,\delta>0$ and every sample size $T$ with $c\,\varepsilon^{-2}\log(m/\delta)\le T\le n$: if the samples of the candidate pairs have a joint law under which, for each ordered pair $(A,B)$ of distinct candidates, the sample $(\mathcal T,M_{\mathcal T})$ is a uniform $T$-subset of $V$ followed by a uniform maximum matching of $\mathcal T_{AB}\times\mathcal T_{BA}$, then with probability at least $1-\delta$ we have $|\hat f(AB;w^*)-f(AB;w^*)|\le\varepsilon$ for all pairs $(A,B)$ simultaneously, where $f$ is the fractional-matching weight of Section 6.1.
--
--   Differences from the source:
--   - reading: T = O((1/ε²) log(m/δ)) → ∃ absolute c > 0 (chosen before V, C, d, ε, δ) such that every T with c·ε⁻²·log(m/δ) ≤ T ≤ n works; reason: the only parameters of the O(·) are ε, δ, m; w = w* is fixed by step (4); T ≤ n because sampling is without replacement
--   - generalization: the same procedure applied to every candidate pair (independently) → any joint law of the per-pair samples whose marginal for each ordered pair is the sampling law; reason: independent per-pair sampling, and one sample per unordered pair read from both sides, are such laws; the union bound needs no independence
--   - reading: f(AB) and f̂(AB) → f = fractional-matching population weight with w = w* (Eq. (17), D with the ⩽ convention); Ŵ_AB counts matched sample pairs with D_{u,v} = 1 and Ŵ_BA uses the mirrored indicator; reason: Section 6.1 defines f as the canonical sampling target; the proof's Ŵ = Σ D_ij Q_ij uses the same indicator
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Theorem 6.2, p. 28 (PDF 30)

import Mathlib
import Definitions.hex_9f.hex_90.Def_DeliberationMatching_FractionalScore
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Theorem 6.2** (arXiv:2511.00986v2, p. 28): sampling `T = O(ε⁻² log(m/δ))` voters per pair of
candidates estimates every tournament weight to within `ε` with probability at least `1 − δ`.
There is an absolute constant `c > 0` such that for every finite electorate and candidate set
(`m = |C|`), every consistent pseudometric, all `ε, δ > 0` and every sample size `T` with
`c · ε⁻² · log(m/δ) ≤ T ≤ n`: whenever the samples of the candidate pairs have a joint law `J`
under which, for each ordered pair `(A, B)` of distinct candidates, the sample `(𝒯, M_𝒯)` is a
uniform `T`-subset followed by a uniform maximum matching of `𝒯_AB × 𝒯_BA`, then with
`J`-probability at least `1 − δ` every pair satisfies `|f̂(AB; w*) − f(AB; w*)| ≤ ε`, where `f` is
the fractional-matching weight of Section 6.1. -/
theorem theorem_6_2 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V C : Type) [Fintype V] [Fintype C] (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ),
        IsPseudometric D → Consistent E D →
        ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        ∀ T : ℕ, c / ε ^ 2 * Real.log (Fintype.card C / δ) ≤ T → T ≤ Fintype.card V →
        ∀ J : PMF (C → C → Finset V × Finset (V × V)),
          (∀ A B : C, A ≠ B → IsSampleLaw E T A B (J.map (fun s => s A B))) →
          ENNReal.ofReal (1 - δ) ≤
            J.toOuterMeasure {s | ∀ A B : C, A ≠ B →
              |sampleWeight E D T wStar A B (s A B) - fracWeight E D wStar A B| ≤ ε} := by sorry

end DeliberationMatching
