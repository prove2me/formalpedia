-- Prove2me | Theorems.hex_75.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBF_pb_sizeStd_main
-- name    : Formalism.FourierDecayAlt.P.PBF.pb_sizeStd_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:48:57.127253+00:00
-- url     : https://prove2.me/theorems/75dc4649-a7f9-57d3-a5e7-f71b3880b73d
-- title:
--   PBF: pb size Std main
-- statement:
--   The PBF construction uses the pb size Std main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormZeroEqSlotPairingOfLe.lean#L151-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormZeroEqSlotPairingOfLe.lean#L151-L291

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBF.pb_sizeStd_main : Formalism.FourierDecayAlt.KB.SizeStd := by sorry
