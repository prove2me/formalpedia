-- Prove2me | Theorems.hex_5d.hex_40.Thm_Formalism_FourierDecayAlt_P_CutMP_toSm_smul
-- name    : Formalism.FourierDecayAlt.P.CutMP.toSm_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:54:02.799038+00:00
-- url     : https://prove2.me/theorems/5d408a3b-0f79-5ffe-b1fc-a261db37ee28
-- title:
--   Cut MP: to Sm smul
-- statement:
--   The Cut MP construction uses the to Sm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutAsm.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutAsm.lean#L30-L44

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_4b.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSystemAdmissibleSize
import Definitions.hex_b7.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFF
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.CutMP.toSm_smul (P : M.Par) (c : ℂ) (u : MA.Qp P.r P.TT → ℂ) : MA.toSm P (c • u) = c • MA.toSm P u := by sorry
