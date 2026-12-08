-- Prove2me | Theorems.hex_cd.hex_1a.Thm_SignedLaplacianCore_biclique_bal_even_mult
-- name    : SignedLaplacianCore.biclique_bal_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:36:59.815244+00:00
-- url     : https://prove2.me/theorems/cd1ae950-44f5-5bbf-ba17-f3ed4117a885
-- title:
--   Biclique bal even mult (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.biclique_bal_even_mult` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L82-L84

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.biclique_bal_even_mult (a : Nat) (ha : 4 ≤ a) :
    2 + 2 + (2 * a - 5) + 1 = 2 * a := by sorry
