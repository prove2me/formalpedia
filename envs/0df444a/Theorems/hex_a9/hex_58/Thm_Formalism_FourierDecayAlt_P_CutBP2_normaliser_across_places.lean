-- Prove2me | Theorems.hex_a9.hex_58.Thm_Formalism_FourierDecayAlt_P_CutBP2_normaliser_across_places
-- name    : Formalism.FourierDecayAlt.P.CutBP2.normaliser_across_places
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:09:43.161924+00:00
-- url     : https://prove2.me/theorems/a95812f0-2fd4-5edd-854d-8aeb683108fc
-- title:
--   Cut BP2: normaliser across places
-- statement:
--   The Cut BP2 construction uses the normaliser across places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormaliserAcrossPlaces.lean#L149-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormaliserAcrossPlaces.lean#L149-L175

import Definitions.hex_00.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqLeShifted
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Definitions.hex_f1.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormaliserAcrossPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP2.normaliser_across_places : NormAtShOfAmaps := by sorry
