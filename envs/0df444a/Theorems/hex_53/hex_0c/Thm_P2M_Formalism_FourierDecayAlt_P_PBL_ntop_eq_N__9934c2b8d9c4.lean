-- Prove2me | Theorems.hex_53.hex_0c.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N__9934c2b8d9c4
-- name    : P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N__9934c2b8d9c4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:33:47.479629+00:00
-- url     : https://prove2.me/theorems/530cac58-4a1f-4fba-bb22-e955efc2b165
-- title:
--   P2 M Formalism Fourier Decay Alt P PBL ntop eq N  9934c2b8d9c4: P2 M Formalism Fourier Decay Alt P PBL ntop eq N  9934c2b8d9c4
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBL ntop eq N  9934c2b8d9c4 construction uses the P2 M Formalism Fourier Decay Alt P PBL ntop eq N  9934c2b8d9c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutIntervalLong.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutIntervalLong.lean#L22-L25

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_21.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneWordEstimate
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_f5.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealWeightedForms
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_64.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleAtOfAdmissibleList
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_e0.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutIntervalLong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N__9934c2b8d9c4 (S : C.HidaSetting E Wp Wq) : (S.Ntop : ℝ) = S.G.N := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBL».«ntop_eq_N'» := P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N__9934c2b8d9c4
