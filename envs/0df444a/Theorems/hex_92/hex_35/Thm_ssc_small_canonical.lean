-- Prove2me | Theorems.hex_92.hex_35.Thm_ssc_small_canonical
-- name    : ssc_small_canonical
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.812066+00:00
-- url     : https://prove2.me/theorems/92359ccc-684b-5295-a1c1-bb88f82e8acc
-- title:
--   Counting small canonical covers by their unions
-- statement:
--   In a family of canonical covers, the number with at most $\ell$ indices is at most $\sum_{r=0}^{k\ell}\binom{n}{r}$ when each input set has size at most $k$. The bound is independent of the number of input sets.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.3, inequality (1), first bound, p. 7

import Definitions.hex_9e.hex_cb.Def_SscFamilies

theorem ssc_small_canonical {n m k ell : ℕ} (sets : Fin m → Finset (Fin n)) (hk : ∀ i, (sets i).card ≤ k)
    (K : Ssc.Family m) (hK : ∀ S ∈ K, Ssc.canonical sets S) :
    (Ssc.small K ell).card ≤ (Finset.range (k*ell+1)).sum (fun r => n.choose r) := by sorry
