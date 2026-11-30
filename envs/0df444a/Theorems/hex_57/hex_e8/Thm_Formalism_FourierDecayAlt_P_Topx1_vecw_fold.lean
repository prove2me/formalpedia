-- Prove2me | Theorems.hex_57.hex_e8.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_fold
-- name    : Formalism.FourierDecayAlt.P.Topx1.vecw_fold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:27.893114+00:00
-- url     : https://prove2.me/theorems/57e83463-bcae-5226-8dc2-b32e5d18be83
-- title:
--   Topx1: vecw fold
-- statement:
--   The Topx1 construction uses the vecw fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L770-L776
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L770-L776

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1

theorem Formalism.FourierDecayAlt.P.Topx1.vecw_fold {X Y : Type*} (V : X → Y) :
    ∀ {t : ℕ} (f : Fin t → X → X) (g : Fin t → Y → Y), (∀ i x, g i (V x) = V (f i x)) → ∀ x : X,
      (List.ofFn g).foldr (fun T h => T h) (V x) = V ((List.ofFn f).foldr (fun T h => T h) x)
  := by sorry
