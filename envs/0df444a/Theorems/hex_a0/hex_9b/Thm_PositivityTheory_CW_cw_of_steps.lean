-- Prove2me | Theorems.hex_a0.hex_9b.Thm_PositivityTheory_CW_cw_of_steps
-- name    : PositivityTheory.CW.cw_of_steps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:19:31.327369+00:00
-- url     : https://prove2.me/theorems/a09b5323-fb72-5665-b495-bb6b0237c707
-- title:
--   CW: cw of steps
-- statement:
--   The CW construction uses the cw of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasselmanWallachAdmissible.lean#L61-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/CasselmanWallachAdmissible.lean#L61-L108

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachLift
import Definitions.hex_cc.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedImageOfSobolevLower
import Definitions.hex_e5.hex_3d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasselmanWallachAdmissible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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

theorem PositivityTheory.CW.cw_of_steps (hM : MaxPr) (hmod : AllIrr fun _ ε _ _ _ σ => ∃ E, KDer ε σ E ∧ Mod ε E) (c5 : C5) (d0 : D0)
    (hL : GlobalTheory.Published.CasselmanWallachLift) (e1a : SmoothSeminormGrowth) (e1b : faceMap_comp_succAbove_castSucc) (e2a : E2a) (e2b : E2b) (e2c : CasimirPairingBound) (e2d : SobolevBoundedPairing)
    (e3a : CasimirPowerSurjectiveSymmetric) (e3b : faceMap_castSucc_comp_eq_succ) (e3c : SmoothMapSeminormBound) (e3d : SobolevNormDomination) : GlobalTheory.Published.CasselmanWallach := by sorry
