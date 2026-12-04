-- Prove2me | Theorems.hex_6b.hex_db.Thm_Formalism_FourierDecayAlt_P_PBP_resG_cast
-- name    : Formalism.FourierDecayAlt.P.PBP.resG_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:09.983635+00:00
-- url     : https://prove2.me/theorems/6bdb2b06-b4bc-57cb-a03e-7fdb8d51e899
-- title:
--   PBP: res G cast
-- statement:
--   The PBP construction uses the res G cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointCoordinates.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointCoordinates.lean#L115-L122

import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_6b.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointCoordinates
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBP.resG_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (hn : n = 1 + ρ) {t : ℂ} (ht : t ≠ 0)
    (J : Mx k n → E) (c : Fin ρ → ℂ) (g : Mx k ρ) :
    resG k n (Fin.last n) J (fun l => PBH.consC t c (Fin.cast hn l)) (D.castM hn.symm (ιLev k 1 ρ g)) =
      ((‖t‖ ^ (2 * n + k) : ℝ) : ℂ) •
        resG k ρ (Fin.last ρ) (fun γ => J (D.castM hn.symm (U.mMap k 1 ρ (Matrix.of fun _ _ => t) γ))) c g := by sorry
