-- Prove2me | Theorems.hex_b9.hex_41.Thm_DynThreshRD_sparse_negative_limit
-- name    : DynThreshRD.sparse_negative_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:34:50.071676+00:00
-- url     : https://prove2.me/theorems/b9410512-cb33-5f3d-b8d6-a9e6a301f334
-- title:
--   The normalized ratio has a negative constant subsequential limit
-- statement:
--   For the one-visit model, let $t_k$ denote its active epochs, $n_k=2^{5t_k}$ and $h_n=n^{-1/5}$ for $n>0$. There is a constant $z<0$ such that
--   $$\sqrt{n_k h_{n_k}}\,\widehat\tau_{RD}(n_k)\;\longrightarrow_p\;z.$$
--   The identified ratio and the stated second-order bias both vanish for this model.
-- source:
--   Counterexample calculation for Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Theorem 5 and Lemma C.5, centered response equation (C.32).

import Definitions.hex_80.hex_b5.Def_DynThreshRD_SparseDesign

namespace DynThreshRD
open SparseDesign in
theorem sparse_negative_limit : ∃ z : ℝ, z<0 ∧ ConvInProb (fun k => sampleLaw model 0 (size k))
    (fun k D => Real.sqrt ((size k:ℝ)*bandwidth (size k)) *
      tauHatRD (1/2) 0 triangle (bandwidth (size k)) (size k) D) z := by sorry
end DynThreshRD
