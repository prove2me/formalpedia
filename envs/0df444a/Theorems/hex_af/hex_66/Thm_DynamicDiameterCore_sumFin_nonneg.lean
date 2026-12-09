-- Prove2me | Theorems.hex_af.hex_66.Thm_DynamicDiameterCore_sumFin_nonneg
-- name    : DynamicDiameterCore.sumFin_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:37:33.888277+00:00
-- url     : https://prove2.me/theorems/af662c2f-c6de-53fa-af03-ce7c686c0dc0
-- title:
--   Sum Fin nonneg (ARR-2026-2ARNEBQZT19X0R7E)
-- statement:
--   Formalized theorem `DynamicDiameterCore.sumFin_nonneg` from **Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams** (`ARR-2026-2ARNEBQZT19X0R7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DynamicDiameterCore.lean` (`ARR-2026-2ARNEBQZT19X0R7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean#L48-L55

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem DynamicDiameterCore.sumFin_nonneg {d : Nat} (f : Fin d → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by sorry
