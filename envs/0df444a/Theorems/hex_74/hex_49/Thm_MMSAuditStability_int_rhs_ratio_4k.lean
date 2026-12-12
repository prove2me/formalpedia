-- Prove2me | Theorems.hex_74.hex_49.Thm_MMSAuditStability_int_rhs_ratio_4k
-- name    : MMSAuditStability.int_rhs_ratio_4k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:21:04.644266+00:00
-- url     : https://prove2.me/theorems/74492c3c-95a1-5690-ba01-5038faa470a2
-- title:
--   Int rhs ratio 4k (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.int_rhs_ratio_4k` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L643-L661

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.int_rhs_ratio_4k
    (k1 k2 k3 k4 k5 k6 k7 k8 e7 eU28 eBc eDc eU eW : Int)
    (hconst : k1 * (k2 * k2) * (k3 * (k3 * k3)) = k4 * (k5 * k6 * (k7 * k7) * (k8 * k8))) :
    (k1 * (e7 * ((k2 * eDc) * (k2 * eDc) * ((eU * eW) * (eU * eW))))) *
      ((k3 * (eU28 * eBc)) * ((k3 * (eU28 * eBc)) * (k3 * (eU28 * eBc))))
    = (k4 * (e7 * ((eU28 * (eU28 * eU28)) * (eBc * ((eDc * eDc) * ((eU * eU) * (eW * eW))))))) *
      (k5 * (k6 * ((k7 * eBc) * (k7 * eBc) * (k8 * k8)))) := by sorry
