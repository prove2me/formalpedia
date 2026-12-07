-- Prove2me | Theorems.hex_cc.hex_95.Thm_StabExtentRank_proposition_B_1
-- name    : StabExtentRank.proposition_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:35.3588+00:00
-- url     : https://prove2.me/theorems/cc95f408-bee8-5aa6-9e57-c4855eda6f0a
-- title:
--   Proposition B.1 — simultaneous full-support reduction
-- statement:
--   Let $V\subseteq\mathcal H_n$ be spanned by $k\ge1$ stabilizer states. Then there are a Clifford unitary $F$ and diagonal Cliffords $D_1,\dots,D_r$ with $r\le2k-1$ such that
--   $$FV\subseteq\operatorname{span}\{D_j|+^n\rangle:1\le j\le r\}.\tag{B.1}$$
--   The same $F$ and list work for every vector of $V$.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Proposition B.1, p. 30

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_29.hex_ae.Def_StabExtentRank_NormalForm

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Proposition B.1 (Simultaneous full-support reduction; arXiv:2610.06819v1, p. 30). If
`V ⊆ H_n` is spanned by `k ≥ 1` stabilizer states, there are a Clifford `F` and diagonal Cliffords
`D_1, …, D_r` with `r ≤ 2k - 1` such that `F V ⊆ span{D_j |+^n⟩}` (eq. (B.1)); the same `F` and
list work for every vector of `V`. -/
theorem proposition_B_1 {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (s : Fin k → QState n)
    (hs : ∀ i, IsStabilizerState (s i)) :
    ∃ F : Op n, IsCliffordUnitary F ∧ ∃ r : ℕ, r ≤ 2 * k - 1 ∧ ∃ D : Fin r → Op n,
      (∀ j, IsDiagClifford (D j)) ∧
      ∀ v ∈ Submodule.span ℂ (Set.range s),
        F *ᵥ v ∈ Submodule.span ℂ (Set.range fun j => D j *ᵥ plusState n) := by sorry

end StabExtentRank
