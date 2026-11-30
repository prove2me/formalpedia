-- Prove2me | Theorems.hex_67.hex_c9.Thm_SpatialHalfspace_FullLabels_cut_info_bound_avg
-- name    : SpatialHalfspace.FullLabels.cut_info_bound_avg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:27.158446+00:00
-- url     : https://prove2.me/theorems/67c9dc5d-e9fb-5334-9043-4e9be3f865cd
-- title:
--   Information crossing a cut around the root (averaged recovery)
-- statement:
--   This is the cut bound behind Theorem 4.3 and Lemma D.2 of the source (combining cut replay, Lemma 2.6 and Lemma 4.1), for independent random inputs at the terminals.
--
--   Fix a $p$-dimensional substrate with terminal set $U$ and a protocol $\Pi$. Each terminal $u$ holds a private bit $\sigma_u$, and the bits $\sigma=(\sigma_u)_{u\in U}$ are uniform on $\{0,1\}^U$. Given $\sigma$, the terminal inputs are independent, with $x_u\sim\kappa_u(\sigma_u)$ for probability laws $\kappa_u(0),\kappa_u(1)$; write $\nu_\sigma=\bigotimes_u\kappa_u(\sigma_u)$. Assume:
--
--   1. $\Pi$ is legal (Definition 2.2) for every input law $\nu_\sigma$ and its edge transcripts are measurable;
--   2. $\mathrm{est}$ maps the root's output to a bit vector, measurably in the inputs and tapes;
--   3. for a set $Q\subseteq U$ of bit-carrying terminals, an integer $r$ and $\gamma\ge0$, the root's estimate disagrees with $\sigma$ on at most $r$ terminals of $Q$ with probability at least $\gamma$, where the probability is over the uniform bits $\sigma$, the inputs and the tapes (an averaged recovery guarantee, as in Lemma D.2).
--
--   Let $W$ be a vertex set containing the root, let $k$ be the number of terminals $u\in Q$ with $\iota(u)\notin W$, and let $B\ge1$ bound the size of every Hamming ball of radius $r$ in $\{0,1\}^k$. Then the expected traffic across the edge boundary of $W$, averaged over $\sigma$, satisfies
--   $$\frac1{2^{|U|}}\sum_{\sigma\in\{0,1\}^U} C_W(\nu_\sigma)\;\ge\;\gamma\,(k-\log_2B)-1,\qquad C_W(\nu)=\sum_{f\in\partial W}\mathbb E_{\nu}|T_f| .$$
--
--   The bits of the terminals of $Q$ outside $W$ stay uniform given everything inside $W$ and the tapes, and by cut replay the root's estimate is a function of that information and of the crossing transcripts, which form a prefix-free code for each fixed tape. Integrating this bound over the radii of balls around the root gives the bit-meter lower bounds.
--
--   **Formalization Note** Both sides are in $[0,\infty]$; the left side is `ENNReal.ofReal` of the real number displayed.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, pp. 19-20 (proof of Lemma D.2) and pp. 10-11 (proof of Theorem 4.3), with Lemmas 2.6 and 4.1

import Definitions.hex_7e.hex_8e.Def_SpatialHalfspace_FullLabels_Protocol

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

open Classical in
/-- Information that must cross a cut, averaged recovery hypothesis (Lemmas 2.6, 4.1 and the cut argument of Theorem 4.3 /
Lemma D.2, for independent random inputs). Each terminal `u` holds a uniform private bit `σ_u`
and an input drawn from `κ u σ_u`, independently across terminals. For a legal protocol (for
every `σ`) whose root estimate `est(ĥ)` recovers the bits on `Q` with at most `r` errors with
probability at least `γ ≥ 0` on average over uniform `σ`, and every vertex set `W` containing the root, the
expected traffic across `∂W`, averaged over uniform `σ`, satisfies
`C̄_W ≥ γ (k − log₂ B) − 1`, where `k` is the number of bit-carrying terminals outside `W` and
`B` bounds the Hamming balls of radius `r` in `{0,1}^k`. -/
theorem cut_info_bound_avg {p : ℕ} {U : Type} [Fintype U] [DecidableEq U] (S : Substrate p U)
    {Inp Out : Type} [MeasurableSpace Inp] (Pr : Protocol S Inp Out)
    (κ : U → Bool → Measure Inp) (hκ : ∀ u b, IsProbabilityMeasure (κ u b))
    (hlegal : ∀ σ : U → Bool, Pr.Legal (Measure.pi fun u => κ u (σ u)))
    (hmeas : Pr.MeasurableTranscripts)
    (est : Out → U → Bool)
    (hest : ∀ u, Measurable fun xR : (U → Inp) × Pr.Tape => est (Pr.rootOutput xR.1 xR.2) u)
    (Q : Finset U) (W : Set (Fin S.N)) (hW : S.root ∈ W) (r : ℕ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hrec : ENNReal.ofReal γ ≤ ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ σ : U → Bool, ((Measure.pi fun u => κ u (σ u)).prod Pr.tapeLaw)
          {xR | (Q.filter fun u => est (Pr.rootOutput xR.1 xR.2) u ≠ σ u).card ≤ r})
    (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ c : {u // u ∈ Q ∧ S.ι u ∉ W} → Bool,
      ((Finset.univ.filter fun ψ : {u // u ∈ Q ∧ S.ι u ∉ W} → Bool =>
        hammingDist ψ c ≤ r).card : ℝ) ≤ B) :
    ENNReal.ofReal (γ * ((Fintype.card {u // u ∈ Q ∧ S.ι u ∉ W} : ℝ) - Real.logb 2 B) - 1) ≤
      ((Fintype.card (U → Bool) : ℝ≥0∞))⁻¹ *
        ∑ σ : U → Bool, Pr.cutTraffic (Measure.pi fun u => κ u (σ u)) W := by sorry

end SpatialHalfspace.FullLabels
