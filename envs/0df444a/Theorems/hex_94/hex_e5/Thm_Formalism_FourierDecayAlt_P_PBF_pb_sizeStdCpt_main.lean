-- Prove2me | Theorems.hex_94.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBF_pb_sizeStdCpt_main
-- name    : Formalism.FourierDecayAlt.P.PBF.pb_sizeStdCpt_main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:34.426255+00:00
-- url     : https://prove2.me/theorems/94e5a8cf-e4f2-5e89-adbd-fd1c2ba37da3
-- title:
--   PBF: pb size Std Cpt main
-- statement:
--   The PBF construction uses the pb size Std Cpt main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SizeStandardCompact.lean#L40-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SizeStandardCompact.lean#L40-L181

import Definitions.hex_16.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PicMemUclsC
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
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

theorem Formalism.FourierDecayAlt.P.PBF.pb_sizeStdCpt_main : Formalism.FourierDecayAlt.KB.SizeStdCpt := by sorry
