-- Prove2me | Theorems.hex_ac.hex_3b.Thm_GlobalTheory_ExpFrame_Inhab_hasLevelSetting
-- name    : GlobalTheory.ExpFrame.Inhab.hasLevelSetting
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:56:53.752522+00:00
-- url     : https://prove2.me/theorems/ac3ba439-5a9e-5cdf-b516-97355fced7af
-- title:
--   Inhab: has Level Setting
-- statement:
--   The Inhab construction uses the has Level Setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwoClassFrameHasLevelSetting.lean#L153-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwoClassFrameHasLevelSetting.lean#L153-L158

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.L2.DIV Formalism.ConjugateSelfDual Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory.ExpFrame.GLInhab (oneVec oneVec_ne_zero grp_oneVec one_mem_dualWeyl)
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Inhab
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.ExpFrame.Inhab.hasLevelSetting {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (F : Frame l ι N) (hF : F.Ok) (lam : ι → ℕ → ℕ)
    (θ : F.I → PadicAlgCl l) (hθ : ∀ i, ‖θ i‖ ≤ 1) : HasLevelSetting l F lam θ := by sorry
