-- Prove2me | Theorems.hex_db.hex_25.Thm_Prove2MeErdos1095_finite_witness_100001_104000000
-- name    : Prove2MeErdos1095.finite_witness_100001_104000000
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-11T19:46:55.59906+00:00
-- url     : https://prove2.me/theorems/db258841-e7aa-5cc7-a8f9-0c154cc24dfc
-- title:
--   Erdős–Selfridge least-common-multiple witnesses from 100,001 to the Schoenfeld cutoff
-- statement:
--   For every integer $100001\le k<104000000$, write $L_k=\operatorname{lcm}(1,\ldots,k)$. There exists an integer $n$ such that
--
--   $$k+1<n<L_k,\qquad p\mid\binom nk\text{ and }p\text{ prime}\;\Longrightarrow\;p>k.$$
--
--   This is the finite multiplier-sieve range between the explicit witnesses through $100000$ and the analytic range where the Schoenfeld estimate applies to both endpoints of the prime window.
-- source:
--   Cinna Davis, The exact exceptions to the Erdős–Selfridge least-common-multiple bound, sections “The multiplier sieve”, “The infinite range” and “The intervals from 100,000 through 4,000,000”, https://itsdavis.com/solved-conjectures/results/erdos-1095-uniform-lcm/proof/. The stated finite range includes the extension of the finite certificate to the cutoff for the Schoenfeld estimate used in this Lean proof.

import Mathlib

theorem Prove2MeErdos1095.finite_witness_100001_104000000 (k : ℕ) (hlo : 100001 ≤ k) (hhi : k < 104000000) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by sorry
