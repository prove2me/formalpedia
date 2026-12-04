-- Prove2me | Theorems.hex_50.hex_43.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_vlet_apply
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.vlet_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:22.518431+00:00
-- url     : https://prove2.me/theorems/50434429-d47c-5f72-a6cc-a15a6ee5384e
-- title:
--   Word Ind Pf: vlet apply
-- statement:
--   The Word Ind Pf construction uses the vlet apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L108-L116

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.vlet_apply {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (σ : Wd.Site A) (l : Wd.Letter ℂ S)
    (e b : Wd.Ix S) :
    Wd.vlet σ l e b = if (∀ c, c ≠ l.intersection_update_fsHerm_neg_one → e c = b c) then
      (if l.plus then Wd.Ts σ l.pt else (Wd.Ts σ l.pt).map star) (e l.intersection_update_fsHerm_neg_one) (b l.intersection_update_fsHerm_neg_one) else 0 := by sorry
