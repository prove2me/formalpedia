-- Prove2me | Theorems.hex_4e.hex_94.Thm_DynamicDiameterCore_sumFin_mul_left
-- name    : DynamicDiameterCore.sumFin_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:37:21.758933+00:00
-- url     : https://prove2.me/theorems/4e949819-eb91-5d79-8532-841b16639441
-- title:
--   Sum Fin mul left (ARR-2026-2ARNEBQZT19X0R7E)
-- statement:
--   Formalized theorem `DynamicDiameterCore.sumFin_mul_left` from **Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams** (`ARR-2026-2ARNEBQZT19X0R7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DynamicDiameterCore.lean` (`ARR-2026-2ARNEBQZT19X0R7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean#L42-L46

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem DynamicDiameterCore.sumFin_mul_left {d : Nat} (c : Int) (f : Fin d → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by sorry
