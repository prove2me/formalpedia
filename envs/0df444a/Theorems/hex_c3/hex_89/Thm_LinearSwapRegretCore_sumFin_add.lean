-- Prove2me | Theorems.hex_c3.hex_89.Thm_LinearSwapRegretCore_sumFin_add
-- name    : LinearSwapRegretCore.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:52:29.887166+00:00
-- url     : https://prove2.me/theorems/c3893041-16a6-5942-875a-5c4f5bdfc8ff
-- title:
--   Sum Fin add (ARR-2026-5G4EGTRH2N9FGTXD)
-- statement:
--   Formalized theorem `LinearSwapRegretCore.sumFin_add` from **Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games** (`ARR-2026-5G4EGTRH2N9FGTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L16-L20

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by sorry
