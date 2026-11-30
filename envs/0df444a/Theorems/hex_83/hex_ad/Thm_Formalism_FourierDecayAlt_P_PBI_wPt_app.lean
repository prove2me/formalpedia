-- Prove2me | Theorems.hex_83.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBI_wPt_app
-- name    : Formalism.FourierDecayAlt.P.PBI.wPt_app
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:48.76533+00:00
-- url     : https://prove2.me/theorems/83ad6c10-7548-509a-b14f-8cceda198492
-- title:
--   PBI: w Pt app
-- statement:
--   The PBI construction uses the w Pt app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadCorrespondenceOfParts.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadCorrespondenceOfParts.lean#L53-L69

import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBI.wPt_app (TT : ℝ) (ζ : ℂ) (h : C.LPt) (n : ℕ) (hh : D.IsLocPt h n) :
    Top.wPt TT n (h ++ [(1, ζ)]) = Complex.normSq ζ / (Complex.normSq ζ - TT) := by sorry
