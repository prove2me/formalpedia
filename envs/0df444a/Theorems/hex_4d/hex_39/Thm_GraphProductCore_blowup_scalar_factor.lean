-- Prove2me | Theorems.hex_4d.hex_39.Thm_GraphProductCore_blowup_scalar_factor
-- name    : GraphProductCore.blowup_scalar_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:56:06.145434+00:00
-- url     : https://prove2.me/theorems/4d390274-7b56-5642-af53-6862ec1d60a2
-- title:
--   Blowup scalar factor: 8. Blow-up spanning tree exponent balance: m^(n-2) * (a*m)^(n*(m-2)) ... and alpha*m^2 scaling
-- statement:
--   8. Blow-up spanning tree exponent balance: m^(n-2) * (a*m)^(n*(m-2)) ... and alpha*m^2 scaling.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.blowup_scalar_factor` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L77-L80

theorem GraphProductCore.blowup_scalar_factor (a m : Nat) :
    a * (m * m) = a * m * m := by sorry
