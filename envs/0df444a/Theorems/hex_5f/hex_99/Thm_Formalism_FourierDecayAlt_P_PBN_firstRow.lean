-- Prove2me | Theorems.hex_5f.hex_99.Thm_Formalism_FourierDecayAlt_P_PBN_firstRow
-- name    : Formalism.FourierDecayAlt.P.PBN.firstRow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:23.380132+00:00
-- url     : https://prove2.me/theorems/5f99439d-ccdd-5a39-acde-a72512930366
-- title:
--   PBN: first Row
-- statement:
--   The PBN construction uses the first Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L39-L49

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_2b.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniRightIntegral
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_5b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellAction
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBF
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {n r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBN.firstRow (hWS : TL.WordStep) (L : LevelData A r) (st : Start A) (hA : TL.AHyp L st) (y : ℂ)
    (u : List (Letter ℂ (Fin n))) (hadm : admitted st (⟨true, 0, y⟩ :: u.map upL)) (e : Ix (Fin n)) :
    ((ofWord L st (⟨true, 0, y⟩ :: u.map upL)).F * TL.bTA L (⟨true, 0, y⟩ :: u.map upL)) (Fin.cons 0 e) e1 =
      TL.aP L y * ((ofWord L st u).F * TL.bTA L u) e e1 := by sorry
