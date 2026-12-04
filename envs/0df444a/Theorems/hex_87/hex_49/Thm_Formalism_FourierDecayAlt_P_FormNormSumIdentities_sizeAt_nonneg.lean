-- Prove2me | Theorems.hex_87.hex_49.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_sizeAt_nonneg
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.sizeAt_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:49.310654+00:00
-- url     : https://prove2.me/theorems/8749796e-e184-5321-87a0-371cec7509e7
-- title:
--   Form Norm Sum Identities: size At nonneg
-- statement:
--   The Form Norm Sum Identities construction uses the size At nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L63-L67

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_5a.hex_62.Thm_Formalism_FourierDecayAlt_P_PBA_sizeAt_nonneg
import Theorems.hex_b1.hex_db.Thm_Formalism_FourierDecayAlt_P_PBB_sizeAt_nonneg
import Theorems.hex_ed.hex_70.Thm_Formalism_FourierDecayAlt_P_PBL_sizeAt_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.sizeAt_nonneg (S : C.HidaSetting E Wp Wq) (v : Fin S.f) (a : List C.Letter) : 0 ≤ S.sizeAt v a := by sorry
