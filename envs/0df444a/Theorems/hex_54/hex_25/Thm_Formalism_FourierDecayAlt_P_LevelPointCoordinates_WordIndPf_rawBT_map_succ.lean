-- Prove2me | Theorems.hex_54.hex_25.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_rawBT_map_succ
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rawBT_map_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:38.985275+00:00
-- url     : https://prove2.me/theorems/5425b68e-3e99-50ee-bf7e-f82dd7f21991
-- title:
--   Word Ind Pf: raw BT map succ
-- statement:
--   The Word Ind Pf construction uses the raw BT map succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L200-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L200-L212

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
import Theorems.hex_d8.hex_63.Thm_CCRuleCW_LieW_tail
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rawBT_map_succ (κ : ℂ) {n : ℕ} (L : List (Wd.Letter ℂ (Fin n))) (x : Wd.Ix (Fin (n + 1)) → ℂ → E) :
    rawBT κ (L.map fun m => (⟨m.plus, m.intersection_update_fsHerm_neg_one.succ, m.pt⟩ : Wd.Letter ℂ (Fin (n + 1)))) x =
      fun e => rawBT κ L (fun b => x (Fin.cons (e 0) b : Wd.Ix (Fin (n + 1)))) (Fin.tail e) := by sorry
