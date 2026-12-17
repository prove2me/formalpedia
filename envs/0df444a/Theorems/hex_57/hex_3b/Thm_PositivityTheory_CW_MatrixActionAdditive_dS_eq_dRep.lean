-- Prove2me | Theorems.hex_57.hex_3b.Thm_PositivityTheory_CW_MatrixActionAdditive_dS_eq_dRep
-- name    : PositivityTheory.CW.MatrixActionAdditive.dS_eq_dRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:51.272733+00:00
-- url     : https://prove2.me/theorems/573b428b-8210-5653-bd12-804575ae6d9d
-- title:
--   Matrix Action Additive: d S eq d Rep
-- statement:
--   The Matrix Action Additive construction uses the d S eq d Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HighestWeightKernel.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HighestWeightKernel.lean#L27-L31

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_ab.hex_54.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HighestWeightKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_b7.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_smE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM IsKHWVec smD smE dS smE_apply)
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.MatrixActionAdditive
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem PositivityTheory.CW.MatrixActionAdditive.dS_eq_dRep (σ : Mx n → (H →L[ℂ] H)) (X : Mx n) (v : H) : dS σ X v = dRep σ X v := by sorry
