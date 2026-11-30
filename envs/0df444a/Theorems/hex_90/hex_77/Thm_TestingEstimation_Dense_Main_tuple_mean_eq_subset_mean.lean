-- Prove2me | Theorems.hex_90.hex_77.Thm_TestingEstimation_Dense_Main_tuple_mean_eq_subset_mean
-- name    : TestingEstimation.Dense.Main.tuple_mean_eq_subset_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:26.81129+00:00
-- url     : https://prove2.me/theorems/9077fb06-af3d-4736-939f-171b47d5804e
-- title:
--   Uniform injective tuples induce uniform subsets
-- statement:
--   Let $m\le n$ and let $F$ be any real function on subsets of $[n]$. Then the average of $F(\{v_1,\dots,v_m\})$ over all injective $m$-tuples $v$ of $[n]$ equals the average of $F(U)$ over all $m$-element subsets $U\subseteq[n]$:
--
--   $$\mathbb E_{v\in[n]^m_{\neq}}F(\{v_1,\dots,v_m\})=\mathbb E_{U\in\binom{[n]}{m}}F(U).$$
--
--   In the proof of Theorem 2 the algorithm draws ordered injective tuples, while the sampling theorem (Theorem 3) is stated for uniform $m$-subsets; each subset arises from exactly $m!$ tuples.
-- source:
--   Paper: Carenini, Kushnir, Seth, Shapira, Testing Implies Distance Estimation with Polynomial Loss (STOC 2027 submission #583), proof of Theorem 2, pp. 16-17 (The algorithm; Correctness for n > N_0; Query complexity).

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace TestingEstimation.Dense.Main

theorem tuple_mean_eq_subset_mean {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n) → ℝ) :
    mean (fun v : Fin m ↪ Fin n => F (Finset.univ.map v)) =
      mean (fun U : {U : Finset (Fin n) // U.card = m} => F U.val) := by sorry

end TestingEstimation.Dense.Main
