-- Prove2me | Theorems.hex_96.hex_33.Thm_Formalism_FourierDecayAlt_P_Topx1_hsInner_sum_smul_left
-- name    : Formalism.FourierDecayAlt.P.Topx1.hsInner_sum_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:52:55.896096+00:00
-- url     : https://prove2.me/theorems/96336512-967b-48af-a5e6-0fcf5ccc0029
-- title:
--   Topx1: hs Inner sum smul left
-- statement:
--   The Topx1 construction uses the hs Inner sum smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L29-L36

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
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.Topx1.hsInner_sum_smul_left [FiniteDimensional ℂ Wq] {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (X : ι → Wq →L[ℂ] Wp) (Y : Wq →L[ℂ] Wp) :
    Formalism.FourierDecayAlt.B.hsInner (∑ j ∈ s, a j • X j) Y = ∑ j ∈ s, a j * Formalism.FourierDecayAlt.B.hsInner (X j) Y := by sorry
