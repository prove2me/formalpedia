-- Prove2me | Theorems.hex_5d.hex_ce.Thm_PositivityTheory_CW_lift_of_steps
-- name    : PositivityTheory.CW.lift_of_steps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:19:47.757411+00:00
-- url     : https://prove2.me/theorems/5dce0d98-4467-5e21-bcdc-af1ffd88d045
-- title:
--   CW: lift of steps
-- statement:
--   The CW construction uses the lift of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasselmanWallachAdmissible.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasselmanWallachAdmissible.lean#L38-L59

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachLift
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedImageOfSobolevLower
import Definitions.hex_e5.hex_3d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasselmanWallachAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4
import Theorems.hex_48.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_lift_of_steps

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

theorem PositivityTheory.CW.lift_of_steps (hM : MaxPr) (hmod : AllIrr fun _ ε _ _ _ σ => ∃ E, KDer ε σ E ∧ Mod ε E) (c4 : C4) (c5 : C5)
    (c6 : C6) (c7 : C7) (d0 : D0) (d1 : D1) (d2 : D2) (d3 : D3) (d4 : D4) (d5 : D5) :
    GlobalTheory.Published.CasselmanWallachLift := by sorry
