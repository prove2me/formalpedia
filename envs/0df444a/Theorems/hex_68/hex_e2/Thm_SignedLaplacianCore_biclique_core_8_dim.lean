-- Prove2me | Theorems.hex_68.hex_e2.Thm_SignedLaplacianCore_biclique_core_8_dim
-- name    : SignedLaplacianCore.biclique_core_8_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:30:05.352488+00:00
-- url     : https://prove2.me/theorems/68e25c25-fa41-51c9-9ad9-2033e021920a
-- title:
--   Biclique core 8 dim: 7. Biclique-frustrated (K_{a,b}, K_{r,s}^-) full 8x8 core dimension balance
-- statement:
--   7. Biclique-frustrated (K_{a,b}, K_{r,s}^-) full 8x8 core dimension balance.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.biclique_core_8_dim` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L62-L66

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.biclique_core_8_dim (a b r s : Nat)
    (hr : 2 ≤ r) (har : r + 2 ≤ a) (hs : 2 ≤ s) (hbs : s + 2 ≤ b) :
    (r - 2) + (a - r - 2) + (s - 2) + (b - s - 2) + 8 = a + b := by sorry
