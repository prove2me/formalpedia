-- Prove2me | Theorems.hex_b9.hex_dd.Thm_ssc_ham_boundary_sparsification
-- name    : ssc_ham_boundary_sparsification
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:43.985037+00:00
-- url     : https://prove2.me/theorems/b9ddd267-1f60-5dcc-9492-5ae77e675d8e
-- title:
--   Sparsification preserving every connected boundary query
-- statement:
--   With d=4(exp(1)n/ell)^2 there are fewer than d^ell subfamilies, each containing fewer than 2 ell d edges. Every connected boundary query has a representative of no greater weight within one of them.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 10

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Mathlib.Analysis.Complex.ExponentialBounds

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_sparsification {m n ell : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (pos : 0<ell) (half : ell≤n/2) :
    let d := 4*(Real.exp 1*n/ell)^2
    ∃ K : Family m, (K.card : ℝ)<d^ell ∧
      (∀ C∈K, C⊆G ∧ (C.card : ℝ)<2*ell*d) ∧
      ∀ (R : EdgeRelation (Fin n)) (S : Finset (Fin m)), Valid src dst G S →
        Connected root (joined (arcRelation src dst S) R) →
        ∃ C∈K, ∃ T⊆C, Valid src dst G T ∧ T.image src=S.image src ∧ T.image dst=S.image dst ∧
          Connected root (joined (arcRelation src dst T) R) ∧ T.sum indexWeight≤S.sum indexWeight := by sorry
