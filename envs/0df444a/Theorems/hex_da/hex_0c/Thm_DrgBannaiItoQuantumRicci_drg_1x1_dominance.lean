-- Prove2me | Theorems.hex_da.hex_0c.Thm_DrgBannaiItoQuantumRicci_drg_1x1_dominance
-- name    : DrgBannaiItoQuantumRicci.drg_1x1_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:53:29.801673+00:00
-- url     : https://prove2.me/theorems/da0c7a3f-1bf0-5a94-a795-0da46205426b
-- title:
--   Drg 1x1 dominance: Theorem 4: Universal `1x1` off-diagonal dominance `kappa_{1x1} = (2k + a1)/4 > a1/4 + 1/v`
-- statement:
--   Theorem 4: Universal `1x1` off-diagonal dominance `kappa_{1x1} = (2k + a1)/4 > a1/4 + 1/v`
--   for every connected DRG with `v >= 4, k >= 2` (including `C_4 = H(2,2) = GQ(1,1)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.drg_1x1_dominance` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L85-L91

theorem DrgBannaiItoQuantumRicci.drg_1x1_dominance (v k a1 : Int) (hv : v ≥ 4) (hk : k ≥ 2) :
    (a1 * v + 4) < (2 * k + a1) * v := by sorry
