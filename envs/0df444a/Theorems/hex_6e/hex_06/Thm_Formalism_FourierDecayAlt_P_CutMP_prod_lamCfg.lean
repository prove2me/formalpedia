-- Prove2me | Theorems.hex_6e.hex_06.Thm_Formalism_FourierDecayAlt_P_CutMP_prod_lamCfg
-- name    : Formalism.FourierDecayAlt.P.CutMP.prod_lamCfg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:35:54.1848+00:00
-- url     : https://prove2.me/theorems/6e067934-4979-5f2a-8ad7-ed5ec92d6948
-- title:
--   Cut MP: prod lam Cfg
-- statement:
--   The Cut MP construction uses the prod lam Cfg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSystemAdmissibleSize.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSystemAdmissibleSize.lean#L17-L31

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_4b.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSystemAdmissibleSize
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
open NumberField Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.CutMP.prod_lamCfg (S : C.HidaSetting E Wp Wq) (v : Fin S.f) (Y : ℝ) : ∏ s, (Y + lamCfg S v s) = S.P v Y := by sorry
