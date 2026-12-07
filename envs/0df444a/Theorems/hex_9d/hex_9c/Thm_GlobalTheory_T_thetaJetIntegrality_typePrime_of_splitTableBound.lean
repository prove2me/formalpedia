-- Prove2me | Theorems.hex_9d.hex_9c.Thm_GlobalTheory_T_thetaJetIntegrality_typePrime_of_splitTableBound
-- name    : GlobalTheory.T.thetaJetIntegrality_typePrime_of_splitTableBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:27.979693+00:00
-- url     : https://prove2.me/theorems/9d9c4b57-4e1c-5032-80fd-544df7d4e494
-- title:
--   T: theta Jet Integrality type Prime of split Table Bound
-- statement:
--   The T construction uses the theta Jet Integrality type Prime of split Table Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaJetIntegralityTypePrimeOfSplitTableBoundStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaJetIntegralityTypePrimeOfSplitTableBoundStatement.lean#L11-L12

import Mathlib
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaJetIntegralityTypePrimeOfSplitTableBound
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_17.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRatIdxOfJetsRatDeg
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_de.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaJetIntegralityTypePrimeOfSplitTableBoundStatement
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.AtG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaJetIntegrality_typePrime_of_splitTableBound : JetSplitAmb → ∀ (D : D7) (EX : ErrX D) (sel : _) (δ : ℂ) (B : Base D D.host.ccK δ) (χ : _) (cD : _), GlobalTheory.ColPeriod.JetLossAll D EX sel B χ cD := by sorry
