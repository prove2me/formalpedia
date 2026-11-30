-- Prove2me | Theorems.hex_65.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBI_det_ptMatN_ne
-- name    : Formalism.FourierDecayAlt.P.PBI.det_ptMatN_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:56:23.626212+00:00
-- url     : https://prove2.me/theorems/65a488a2-787f-57e7-8c2a-41988593fca9
-- title:
--   PBI: det pt Mat N ne
-- statement:
--   The PBI construction uses the det pt Mat N ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadCorrespondenceOfParts.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadCorrespondenceOfParts.lean#L39-L51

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

theorem Formalism.FourierDecayAlt.P.PBI.det_ptMatN_ne (h : C.LPt) (n : ℕ) (hh : D.IsLocPt h n) : (D.ptMatN h n).det ≠ 0 := by sorry
