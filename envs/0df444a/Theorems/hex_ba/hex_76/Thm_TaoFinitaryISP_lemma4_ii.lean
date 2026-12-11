-- Prove2me | Theorems.hex_ba.hex_76.Thm_TaoFinitaryISP_lemma4_ii
-- name    : TaoFinitaryISP.lemma4_ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:06:03.212976+00:00
-- url     : https://prove2.me/theorems/ba76500a-db39-5751-afe3-9e77fece426c
-- title:
--   Lemma 4 (ii): compactness of tight unit vectors
-- statement:
--   If $F$ is a growth function, $0<N_1<N_2<\cdots$, and for each $m$ the unit vector $v^{(m)}$ is $F,N_1,\dots,N_m$-tight, then a subsequence of $v^{(m)}$ converges in norm to an $F,N_1,N_2,\dots$-tight unit vector.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Lemma 4 (ii)

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem lemma4_ii (F : ℕ → ℕ) (hF : IsGrowthFunction F) (N : ℕ → ℕ) (hN : IsIncSeq N)
    (vs : ℕ → L2)
    (hvs : ∀ k, ‖vs k‖ = 1 ∧ IsTupleTight F (List.ofFn fun i : Fin (k + 1) => N i) (fun j => vs k j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : L2, ‖v‖ = 1 ∧ IsSeqTight F N (fun j => v j) ∧
      Filter.Tendsto (fun k => vs (φ k)) Filter.atTop (nhds v) := by sorry

end TaoFinitaryISP
