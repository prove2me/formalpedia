-- Prove2me | Theorems.hex_62.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_herm_pd
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.herm_pd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:35.70104+00:00
-- url     : https://prove2.me/theorems/62283ccd-515e-5e47-97ba-b090641f181d
-- title:
--   S7: herm pd
-- statement:
--   The S7 construction uses the herm pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L41-L48

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.herm_pd (v w : Mat k r → Fin (2 * r + k + 1) → ℂ) {a b : ℕ}
    (hv : ∀ j, U.IsPolyDeg a (fun g => v g j)) (hw : ∀ j, U.IsPolyDeg b (fun g => star (w g j))) :
    U.IsPolyDeg (b + a) (fun g => herm (Hpk k r) (v g) (w g)) := by sorry
