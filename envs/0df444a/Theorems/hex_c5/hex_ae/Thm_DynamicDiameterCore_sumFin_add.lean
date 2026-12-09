-- Prove2me | Theorems.hex_c5.hex_ae.Thm_DynamicDiameterCore_sumFin_add
-- name    : DynamicDiameterCore.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:37:11.181943+00:00
-- url     : https://prove2.me/theorems/c5aedab7-af80-53f8-b281-94826fd603c8
-- title:
--   Sum Fin add (ARR-2026-2ARNEBQZT19X0R7E)
-- statement:
--   Formalized theorem `DynamicDiameterCore.sumFin_add` from **Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams** (`ARR-2026-2ARNEBQZT19X0R7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DynamicDiameterCore.lean` (`ARR-2026-2ARNEBQZT19X0R7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean#L36-L40

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem DynamicDiameterCore.sumFin_add {d : Nat} (f g : Fin d → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by sorry
