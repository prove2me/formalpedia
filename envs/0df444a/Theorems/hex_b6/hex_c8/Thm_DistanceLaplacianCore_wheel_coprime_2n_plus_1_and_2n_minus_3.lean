-- Prove2me | Theorems.hex_b6.hex_c8.Thm_DistanceLaplacianCore_wheel_coprime_2n_plus_1_and_2n_minus_3
-- name    : DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_2n_minus_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:55:40.537552+00:00
-- url     : https://prove2.me/theorems/b6c896a8-ecf4-5757-bc30-8a559fea3fcc
-- title:
--   Wheel coprime 2n plus 1 and 2n minus 3 (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_2n_minus_3` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L78-L86

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_2n_minus_3 (n : Nat) (hn : 2 ≤ n) :
    Nat.gcd (2 * n + 1) (2 * n - 3) = 1 := by sorry
