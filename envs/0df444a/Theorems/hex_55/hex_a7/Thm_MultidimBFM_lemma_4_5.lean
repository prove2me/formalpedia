-- Prove2me | Theorems.hex_55.hex_a7.Thm_MultidimBFM_lemma_4_5
-- name    : MultidimBFM.lemma_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:10:49.861403+00:00
-- url     : https://prove2.me/theorems/55a7746d-bd13-57aa-898b-fa22aee3cfac
-- title:
--   Lemma 4.5 — pruning a budget-feasible set to cost ≤ B/2 and value ≈ Val (general costs) (corrected: Val > 0 or max_{e∈S} g(e) > 0)
-- statement:
--   Let $g:2^U\to\mathbb R_+$ be subadditive (normalized), $c(S)=\sum_ic_i(S\cap G_i)$ for monotone normalized player costs, $\mathrm{Val}\ge0$ and $S\subseteq U$ with $\mathrm{Val}>0$ or $\max_{e\in S}g(e)>0$, with $c(S)\le B$. Then there is $T\subseteq S$ with $c(T)\le B/2$ and
--   $$\min\{g_{-1}(S)-\mathrm{Val},\ \mathrm{Val}-\max_{e\in S}g(e)\}<g(T)\le\mathrm{Val}.$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - reading: g : 2^U → ℝ₊ subadditive → additionally g(∅) = 0; reason: the standing normalization of p. 10 ("we will always assume that v is normalized"); g plays the role of a valuation
--   - correction: Val ∈ ℝ₊ (Lemma 4.5) → 0 ≤ Val and (0 < Val or 0 < max_{e ∈ S} g(e)); reason: at Val = 0 the claim fails exactly when g(e) = 0 for every e ∈ S (then g vanishes on all subsets of S by subadditivity and the strict inequality reads 0 < 0; e.g. g ≡ 0, DISPROOF.md §3); when Val = 0 and some e ∈ S has g(e) > 0, T = ∅ satisfies the claim, so only the failing case is excluded
--   - encoding: max_{e ∈ S} g(e) → fmax S (g {·}), which is 0 for S = ∅; reason: for S = ∅ the set T = ∅ satisfies the claim under the paper’s convention max ∅ = −∞ and under this one
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 4.5, p. 17, PDF 18

import Mathlib
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting

namespace MultidimBFM

/-- **Lemma 4.5** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design,
arXiv:2508.09367v3, Lemma 4.5, p. 17, PDF 18; corrected: `Val > 0` or `max_{e ∈ S} g(e) > 0`).
Let `g : 2^U → ℝ₊` be subadditive, `Val ∈ ℝ₊`, and `S ⊆ U` with `c(S) ≤ B`, excluding the case
`Val = 0 = max_{e ∈ S} g(e)`. Then there is `T ⊆ S` with `c(T) ≤ B/2` and
`min{g_{-1}(S) − Val, Val − max_{e ∈ S} g(e)} < g(T) ≤ Val`.

**Formalization Note.** `c(S) = Σ_i c_i(S ∩ G_i)` for monotone normalized player cost functions.
The printed `Val ∈ ℝ₊` admits `Val = 0`. There the claim fails exactly when every `e ∈ S` has
`g(e) = 0` (`g ≡ 0`: `0 < g(T) = 0`; subadditivity then makes `g` vanish on all `T ⊆ S`), and
holds otherwise (`T = ∅`). So only that case is excluded: `0 ≤ Val` and
`0 < Val ∨ 0 < max_{e ∈ S} g(e)` (DISPROOF.md). `max_{e ∈ S} g(e)` is `fmax S (g {·})` (`0` for
`S = ∅`, where `T = ∅` satisfies the claim for `Val > 0` under either convention). `g(∅) = 0` is
the standing normalization. -/
theorem lemma_4_5 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (B : ℝ) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g)
    (Val : ℝ) (hVal0 : 0 ≤ Val) (S : Finset (Fin n))
    (hVal : 0 < Val ∨ 0 < fmax S (fun e => g {e})) (hS : totalCost owner c S ≤ B) :
    ∃ T ⊆ S, totalCost owner c T ≤ B / 2 ∧
      min (vMinusOne owner g S - Val) (Val - fmax S (fun e => g {e})) < g T ∧ g T ≤ Val := by sorry

end MultidimBFM
