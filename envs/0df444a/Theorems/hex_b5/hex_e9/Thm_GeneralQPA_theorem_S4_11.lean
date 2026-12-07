-- Prove2me | Theorems.hex_b5.hex_e9.Thm_GeneralQPA_theorem_S4_11
-- name    : GeneralQPA.theorem_S4_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:57.493233+00:00
-- url     : https://prove2.me/theorems/b5e9e842-300b-53c4-bf94-db94b7b2df7a
-- title:
--   Theorem S4.11 — off-target single-box removal has sector-wise utility of order $1/n$
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum, $0<\epsilon<\min_{i<j}D_{i,j}$, $m=1$ and an off-target removal row $\ell\ne k$. Let $t$ be the path-graph edge variables for the reindexed spectrum $q$ of Eq. (S56) and $\tilde\Delta_{i,j}=\Delta_{i,j}+(j-i)$. Then:
--
--   1. the utility component is exactly
--   $$f^{[\varsigma-e_\ell][1]}_{[\varsigma],\mathrm{all}}(t)=\prod_{\substack{i=1\\ i\ne\ell}}^{k-1}\Big(1-\frac{t_{i,d}+1}{\tilde\Delta_{i,\ell}+1}\Big)\prod_{\substack{i=k\\ i\ne\ell-1}}^{d-1}\Big(1+\frac{t_{i,d}}{\tilde\Delta_{i+1,\ell}+1}\Big)\times\begin{cases}-\dfrac{t_{\ell,d}}{\tilde\Delta_{k,\ell}+1},&\ell<k,\\[2mm]\dfrac{t_{\ell-1,d}+1}{\tilde\Delta_{k,\ell}+1},&\ell>k;\end{cases}$$
--   2. uniformly on $R_\epsilon$, it equals $t_{\ell,d}/\Delta_{\ell,k}$ ($\ell<k$), resp. $(t_{\ell-1,d}+1)/\Delta_{k,\ell}$ ($\ell>k$), up to $O^{(n)}_{d,r,\epsilon}(n^{-2}s^{\|t\|_1})$;
--   3. the sector-wise utility is
--   $$ {}^kf^{[\varsigma-e_\ell][1]}_{[\varsigma],\mathrm{all}}=\frac1{\Delta_{k,\ell}}\frac{p_k}{D_{k,\ell}}+O^{(n)}_{d,r,\epsilon}(n^{-2})$$
--   uniformly on $R_\epsilon$.
--
--   Off-target removals therefore contribute only at order $1/n$.
--
--   Differences from the source:
--   - generalization: the exact product formula (S137) stated in the asymptotic setting → the exact formula for every sector [ς] ⊢_d n with [ς − e_ℓ] valid; reason: the formula is the specialization of Theorem S2.8 and needs no typicality; on R_ϵ it is the stated identity
--   - reading: O^{(n)}_{d,r,ϵ}(n^{−2} s^{‖t‖₁}) for some s → for every s > 1, constants K, N depending on s; reason: the proof of Theorem S4.10 picks any s > 1
--   - reading: the expansions (S137)–(S138) without an explicit domain → uniformly over [ς̄] ∈ R_ϵ; reason: the O-subscript ϵ and the surrounding Section S4
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: O^{(n)} / o-terms with subscripts → explicit ∃ K, N (resp. ∀ η ∃ N) quantifiers placed before the uniformly quantified variables; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.11, p. 25 (PDF 41)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.11 (Single-output off-target asymptotics), PDF 41. For `m = 1` and an off-target
removal row `ℓ ≠ k`, with `t` the path-graph variables of the reindexed spectrum `q` (Eq. (S56)):
(S137) the utility component equals
`Π_{i<k, i≠ℓ} (1 − (t_{i,d}+1)/(∆̃_{i,ℓ}+1)) Π_{k≤i≤d−1, i≠ℓ−1} (1 + t_{i,d}/(∆̃_{i+1,ℓ}+1)) × {−t_{ℓ,d}/(∆̃_{k,ℓ}+1) (ℓ<k); (t_{ℓ−1,d}+1)/(∆̃_{k,ℓ}+1) (ℓ>k)}`
and is `{t_{ℓ,d}/∆_{ℓ,k} (ℓ<k); (t_{ℓ−1,d}+1)/∆_{k,ℓ} (ℓ>k)} + O^{(n)}_{d,r,ϵ}(n^{−2} s^{‖t‖₁})`
uniformly on `R_ϵ`; (S138) `kf^{[ς−e_ℓ] [1]}_{[ς], all} = (1/∆_{k,ℓ}) p_k/D_{k,ℓ} + O^{(n)}_{d,r,ϵ}(n^{−2})`
uniformly on `R_ϵ`. Indices are 0-based. -/
theorem theorem_S4_11 {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k ℓ : Fin d)
    (hℓ : ℓ ≠ k) (ϵ : ℝ) (hϵ : IsAdmissibleEps p ϵ) :
    let q := reindexSpectrum p k
    let Δt : YD d → Fin d → Fin d → ℝ := fun ς i j => (shiftedGap ς i j : ℝ)
    let Δn : YD d → ℕ → Fin d → ℝ := fun ς a j => if h : a < d then (shiftedGap ς ⟨a, h⟩ j : ℝ) else 0
    let comp : YD d → (Edge d → ℕ) → ℝ := fun ς t =>
      (∏ i ∈ Finset.univ.filter (fun i => i < k ∧ i ≠ ℓ),
          (1 - ((tLast t i.val : ℝ) + 1) / (Δt ς i ℓ + 1))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i ∧ i.val + 1 < d ∧ i.val + 1 ≠ ℓ.val),
          (1 + (tLast t i.val : ℝ) / (Δn ς (i.val + 1) ℓ + 1))) *
        (if ℓ < k then -(tLast t ℓ.val : ℝ) / (Δt ς k ℓ + 1)
          else ((tLast t (ℓ.val - 1) : ℝ) + 1) / (Δt ς k ℓ + 1))
    let lead : YD d → (Edge d → ℕ) → ℝ := fun ς t =>
      if ℓ < k then (tLast t ℓ.val : ℝ) / (gap ς ℓ k : ℝ)
      else ((tLast t (ℓ.val - 1) : ℝ) + 1) / (gap ς k ℓ : ℝ)
    (∀ n : ℕ, ∀ ς ∈ partitionsOf d n, RemovableAt ς ℓ → ∀ w ∈ gtPatterns ς,
      utilityComponent ς (ς - unitVec ℓ) 1 ⟨d - 1, by omega⟩ w =
        comp ς (tVec (pathGraphOf q) w)) ∧
    (∀ s > (1 : ℝ), ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion p ϵ → ∀ w ∈ gtPatterns ς,
        |comp ς (tVec (pathGraphOf q) w) - lead ς (tVec (pathGraphOf q) w)| ≤
          K * s ^ tNorm (tVec (pathGraphOf q) w) / (n : ℝ) ^ 2) ∧
    (∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion p ϵ →
      |sectorUtilityAll ς (ς - unitVec ℓ) 1 k p -
          (1 / (gap ς k ℓ : ℝ)) * (p k / specGap p k ℓ)| ≤ K / (n : ℝ) ^ 2) := by sorry

end GeneralQPA
