-- Prove2me | Theorems.hex_ad.hex_0b.Thm_DistanceLaplacianCore_wheel_odd_mult_sum
-- name    : DistanceLaplacianCore.wheel_odd_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:55:52.296857+00:00
-- url     : https://prove2.me/theorems/ad0bbc17-b82c-5da1-9b58-1baf9a73a26f
-- title:
--   Wheel odd mult sum (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.wheel_odd_mult_sum` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L93-L95

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.wheel_odd_mult_sum (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 1) + 2 + 1 = (2 * k + 1) + 1 := by sorry
