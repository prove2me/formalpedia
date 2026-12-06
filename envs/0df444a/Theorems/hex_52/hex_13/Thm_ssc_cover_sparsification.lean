-- Prove2me | Theorems.hex_52.hex_13.Thm_ssc_cover_sparsification
-- name    : ssc_cover_sparsification
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.552258+00:00
-- url     : https://prove2.me/theorems/52132708-51a0-5995-a018-b7251f442f70
-- title:
--   Set cover sparsification preserves the optimum and bounds the number and size of instances
-- statement:
--   For $2k\ell\le n$ and $d=(6n/(k\ell))^k$, there is a collection of fewer than $d^\ell$ subinstances, each containing fewer than $2\ell d$ input sets. For every budget $r$, an input has a cover of size at most $r$ if and only if a subinstance does. This includes infeasible inputs. The statement certifies the combinatorial properties of the output.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Lemma 4.1, preservation and both size bounds, p. 7

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Real.Basic

theorem ssc_cover_sparsification {n m k ell : ℕ} (sets : Fin m → Finset (Fin n))
    (hk : 0 < k) (hell : 0 < ell) (hrange : 2*(k*ell) ≤ n)
    (hsizes : ∀ i, (sets i).card ≤ k) :
    let d := (6*(n : ℝ)/(k*ell : ℕ))^k
    ∃ K : Ssc.Family m, (K.card : ℝ) < d^ell ∧
      (∀ C ∈ K, (C.card : ℝ) < 2*ell*d) ∧ ∀ r : ℕ,
      (∃ S : Finset (Fin m), Ssc.covered sets S = Finset.univ ∧ S.card ≤ r) ↔
      (∃ C ∈ K, ∃ T ⊆ C, Ssc.covered sets T = Finset.univ ∧ T.card ≤ r) := by sorry
