-- Prove2me | Theorems.hex_c6.hex_ac.Thm_DistanceLaplacianCore_wheel_even_mult_sum
-- name    : DistanceLaplacianCore.wheel_even_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:56:09.093171+00:00
-- url     : https://prove2.me/theorems/c6acff61-f349-54b6-b414-c3d09d6b9053
-- title:
--   Wheel even mult sum (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.wheel_even_mult_sum` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L97-L99

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.wheel_even_mult_sum (m : Nat) (hm : 2 ≤ m) :
    (2 * m - 2) + 1 + 1 + 1 = 2 * m + 1 := by sorry
