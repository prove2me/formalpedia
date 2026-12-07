-- Prove2me | Theorems.hex_55.hex_16.Thm_GeneralQPA_corollary_S5_19
-- name    : GeneralQPA.corollary_S5_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:01.636915+00:00
-- url     : https://prove2.me/theorems/55165fd2-75bf-575c-984f-53f9ef2fd9ff
-- title:
--   Corollary S5.19 — Weyl averages of nondecreasing occupancy observables grow when boxes are added
-- statement:
--   Let $[\varsigma]$ and $[\varrho]$ be Young diagrams with $[\varrho]\ge[\varsigma]$ (obtained by adding boxes), $F:\mathbb Z_{\ge0}\to\mathbb R$ nondecreasing, $k\in\{1,\dots,d\}$ and $p\in\mathbb R^d_{>0}$. Then, with $\#_k$ the number of entries $k$ of a Weyl tableau,
--
--   $$\langle F(\#_k)\rangle_{W(p,[\varsigma])}\le\langle F(\#_k)\rangle_{W(p,[\varrho])}.$$
--
--   Differences from the source:
--   - reading: '[ϱ] obtained from [ς] by adding boxes' → ϱ_i ≥ ς_i for every row, both ordinary diagrams; reason: the containment of diagrams
--   - encoding: Weyl tableaux and #_k → GT patterns with #_k = Σ_i w_{i,k} − Σ_i w_{i,k−1}; reason: the standard bijection (Eq. (S97))
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S5.19, p. 50 (PDF 66)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S5.19 (Monotonicity of occupancy observables), PDF 66. If `[ϱ] ≥ [ς]` (obtained by
adding boxes), `F : ℤ_{≥0} → ℝ` nondecreasing, `k` any symbol and `p ∈ ℝ^d_{>0}`, then
`⟨F(#_k)⟩_{W(p,[ς])} ≤ ⟨F(#_k)⟩_{W(p,[ϱ])}` (Eq. (S349)). -/
theorem corollary_S5_19 {d : ℕ} (ς ϱ : YD d) (hς : IsYD ς) (hϱ : IsYD ϱ) (hς0 : ∀ i, 0 ≤ ς i)
    (hle : ∀ i, ς i ≤ ϱ i) (F : ℕ → ℝ) (hF : Monotone F) (k : Fin d) (p : Fin d → ℝ)
    (hp : ∀ i, 0 < p i) :
    weylAvg ς p (fun w => F (weightCount w k).toNat) ≤
      weylAvg ϱ p (fun w => F (weightCount w k).toNat) := by sorry

end GeneralQPA
