-- Prove2me | Theorems.hex_4f.hex_20.Thm_MMSAuditStability_evalColsSum_eq_evalBHomRect
-- name    : MMSAuditStability.evalColsSum_eq_evalBHomRect
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:23:57.053198+00:00
-- url     : https://prove2.me/theorems/4f2033e7-617e-5474-83eb-ffae905803af
-- title:
--   Eval Cols Sum eq eval BHom Rect (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.evalColsSum_eq_evalBHomRect` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L754-L776

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.evalColsSum_eq_evalBHomRect (U1 U2 U3 U4 x y aw bw : Int) (du dw : Nat) (P : BPoly) :
    evalColsSum x y aw bw dw (P.map (toHomSubst U1 U2 U3 U4 du)) 0 (du + 1)
    = evalBHom (U1 * x + U2 * y) (U3 * x + U4 * y) du aw bw dw P := by sorry
