-- Prove2me | Theorems.hex_76.hex_78.Thm_DistanceLaplacianCore_hypercube_tr_dvd_dq_mid
-- name    : DistanceLaplacianCore.hypercube_tr_dvd_dq_mid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:56:38.217038+00:00
-- url     : https://prove2.me/theorems/7678cbd8-237f-5922-bb76-9b3dc07dd4c1
-- title:
--   Hypercube tr dvd dq mid (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.hypercube_tr_dvd_dq_mid` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L160-L167

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.hypercube_tr_dvd_dq_mid (d : Nat) (hd : 3 ≤ d) :
    (d * 2 ^ (d - 1)) ∣ (d * 2 ^ (2 * d - 3)) := by sorry
