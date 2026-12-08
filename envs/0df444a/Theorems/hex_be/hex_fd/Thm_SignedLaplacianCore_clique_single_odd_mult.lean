-- Prove2me | Theorems.hex_be.hex_fd.Thm_SignedLaplacianCore_clique_single_odd_mult
-- name    : SignedLaplacianCore.clique_single_odd_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:18:56.209514+00:00
-- url     : https://prove2.me/theorems/befd0e72-7d7b-525c-87e3-a4324fe8be61
-- title:
--   Clique single odd mult: 4. Single negative edge (K_n, K_2^-): odd and even multiplicity balances
-- statement:
--   4. Single negative edge (K_n, K_2^-): odd and even multiplicity balances.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.clique_single_odd_mult` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L34-L37

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_single_odd_mult (n : Nat) (hn : 4 ≤ n) :
    3 + (n - 4) + 1 = n := by sorry
