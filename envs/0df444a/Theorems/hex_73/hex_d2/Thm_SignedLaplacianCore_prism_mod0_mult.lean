-- Prove2me | Theorems.hex_73.hex_d2.Thm_SignedLaplacianCore_prism_mod0_mult
-- name    : SignedLaplacianCore.prism_mod0_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:47:35.766398+00:00
-- url     : https://prove2.me/theorems/73d24e92-5e7c-5c20-a51a-1c5a749d74e1
-- title:
--   Prism mod0 mult (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.prism_mod0_mult` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L127-L129

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.prism_mod0_mult (r : Nat) (hr : 1 ≤ r) :
    (8 * r - 4) + 2 + 2 = 2 * (4 * r) := by sorry
