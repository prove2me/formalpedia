-- Prove2me | Theorems.hex_98.hex_d9.Thm_PositivityTheory_CW_model_of
-- name    : PositivityTheory.CW.model_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T22:19:25.514346+00:00
-- url     : https://prove2.me/theorems/98d928f2-d40f-5d2e-8220-6c223fdb2dff
-- title:
--   CW: model of
-- statement:
--   The CW construction uses the model of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasselmanWallachAdmissible.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasselmanWallachAdmissible.lean#L13-L19

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachLift
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedImageOfSobolevLower
import Definitions.hex_e5.hex_3d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasselmanWallachAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW

theorem PositivityTheory.CW.model_of (c1 : C1) (c2a : CardSubmodulesOfIndexLePow) (c2b : CardSubmodulesAndLinearEquivBounds) (c3a : HighestWeightSpaceFinite) (c3b : HighestWeightIntegral) (c3d : KTypesBoundedFinite) :
    AllIrr fun _ ε _ _ _ σ => ∃ E, KDer ε σ E ∧ Mod ε E := by sorry
