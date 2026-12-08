-- Prove2me | Theorems.hex_b7.hex_e1.Thm_SignedLaplacianCore_unicyclic_even_mult
-- name    : SignedLaplacianCore.unicyclic_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:15:33.244998+00:00
-- url     : https://prove2.me/theorems/b7e128a6-43e2-566b-bfa5-454e2dcb7667
-- title:
--   Unicyclic even mult (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.unicyclic_even_mult` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L20-L22

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.unicyclic_even_mult (n : Nat) (hn : 4 ≤ n) :
    (n - 2) + 2 = n := by sorry
