-- Prove2me | Theorems.hex_aa.hex_ef.Thm_AutobidInapprox_maxcover_csp_encoding
-- name    : AutobidInapprox.maxcover_csp_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:21:51.423314+00:00
-- url     : https://prove2.me/theorems/aaefe5a2-6d00-512d-9063-945244b99e6a
-- title:
--   The label CSP encodes MaxCover
-- statement:
--   This is the observation in Section 4.1 that the class of label CSPs used for Theorems 4.5 and 4.9 contains MaxCover, so that Feige's hardness result (Theorem 4.2) transfers to it.
--
--   Let $U$ be a finite universe, $\Sigma$ a finite nonempty index set, and $\mathcal F=(F_\sigma)_{\sigma\in\Sigma}$ a family of subsets of $U$. Fix a budget $q\in\mathbb N$ and a number $\gamma\in\mathbb R$. The CSP has $q$ variables $z_1,\dots,z_q$ with labels in $\Sigma$; a labeling is a map $z:\{1,\dots,q\}\to\Sigma$, and $z_{i,\sigma}=1$ exactly when $z_i=\sigma$. For each element $u\in U$ there is one clause
--   $$C_u=\bigvee_{(i,\sigma)\,:\,u\in F_\sigma} z_{i,\sigma},$$
--   satisfied by $z$ when $z_i=\sigma$ for some $(i,\sigma)$ with $u\in F_\sigma$. Let $\mathrm{sat}(z)$ be the number of clauses satisfied by $z$. Then:
--
--   1. **Completeness.** If some subfamily $A\subseteq\Sigma$ with $|A|\le q$ covers $U$, then some labeling satisfies every clause: $\mathrm{sat}(z)=|U|$.
--
--   2. **Soundness.** If every subfamily $A\subseteq\Sigma$ with $|A|\le q$ covers at most $\gamma|U|$ elements, then $\mathrm{sat}(z)\le\gamma|U|$ for every labeling $z$.
--
--   Soundness covers the paper's remark that the encoding "makes allowance for selecting the same subset more than once": a labeling may repeat a set, but it still uses at most $q$ distinct sets. With $\gamma=1-1/e+\delta$, Feige's gap for MaxCover becomes the gap between $|\mathcal C|$ and $(1-1/e+\delta)|\mathcal C|$ satisfied clauses that the reductions of Section 4 start from.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.1, p. 19 (paragraph 'Maximum cover': the CSP class encompasses MaxCover; selecting the same subset more than once preserves soundness)

import Mathlib

namespace AutobidInapprox

/-- **The label CSP encodes MaxCover** (arXiv:2602.09110v1, Section 4.1, p. 19). Given a family
`F : ι → Finset U` and a budget `q`, take `q` variables `z_1, …, z_q` with labels in `ι` and one
clause `C_u = ⋁_{(i,σ) : u ∈ F σ} z_{i,σ}` per element `u`. Completeness: a cover by at most `q`
sets yields a labeling satisfying every clause. Soundness ("selecting the same subset more than once
preserves soundness"): if every at most `q`-subfamily covers at most `γ|U|` elements, every labeling
satisfies at most `γ|U|` clauses. -/
theorem maxcover_csp_encoding {U ι : Type} [Fintype U] [Fintype ι] [Nonempty ι] [DecidableEq U]
    [DecidableEq ι] (F : ι → Finset U) (q : ℕ) (γ : ℝ) :
    let C : U → Finset (Fin q × ι) := fun u => Finset.univ.filter (fun p => u ∈ F p.2)
    let sat : (Fin q → ι) → ℕ := fun z =>
      (Finset.univ.filter (fun u => ∃ p ∈ C u, z p.1 = p.2)).card
    ((∃ A : Finset ι, A.card ≤ q ∧ A.biUnion F = Finset.univ) → ∃ z, sat z = Fintype.card U) ∧
    ((∀ A : Finset ι, A.card ≤ q → ((A.biUnion F).card : ℝ) ≤ γ * Fintype.card U) →
      ∀ z, (sat z : ℝ) ≤ γ * Fintype.card U) := by
  sorry

end AutobidInapprox
