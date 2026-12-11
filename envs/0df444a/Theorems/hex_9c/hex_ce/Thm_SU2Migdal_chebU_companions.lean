-- Prove2me | Theorems.hex_9c.hex_ce.Thm_SU2Migdal_chebU_companions
-- name    : SU2Migdal.chebU_companions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:10:10.777288+00:00
-- url     : https://prove2.me/theorems/9ccef7eb-bfee-5632-896d-f9a81a7a7afe
-- title:
--   Cheb U companions: Forward and reverse companion differential identities for all n
-- statement:
--   Forward and reverse companion differential identities for all n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.chebU_companions` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L262-L291

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.chebU_companions (n : Nat) (w : Int) :
    ((1 - w * w) * pEval (pDeriv (chebU (n + 1))) w =
      -((n : Int) + 1) * w * pEval (chebU (n + 1)) w + ((n : Int) + 2) * pEval (chebU n) w)
    ∧
    ((1 - w * w) * pEval (pDeriv (chebU n)) w =
      ((n : Int) + 2) * w * pEval (chebU n) w - ((n : Int) + 1) * pEval (chebU (n + 1)) w) := by sorry
