-- Prove2me | Theorems.hex_7a.hex_2e.Thm_DistanceLaplacianCore_wheel_coprime_4m_plus_1_and_m
-- name    : DistanceLaplacianCore.wheel_coprime_4m_plus_1_and_m
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:55:31.918127+00:00
-- url     : https://prove2.me/theorems/7a2e0dc1-3ff9-5fc6-b27f-d05eadc439c1
-- title:
--   Wheel coprime 4m plus 1 and m (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.wheel_coprime_4m_plus_1_and_m` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L64-L76

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.wheel_coprime_4m_plus_1_and_m (m : Nat) :
    Nat.gcd (4 * m + 1) m = 1 := by sorry
