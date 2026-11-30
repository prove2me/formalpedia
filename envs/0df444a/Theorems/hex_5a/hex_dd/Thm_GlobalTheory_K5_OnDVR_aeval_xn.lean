-- Prove2me | Theorems.hex_5a.hex_dd.Thm_GlobalTheory_K5_OnDVR_aeval_xn
-- name    : GlobalTheory.K5.OnDVR.aeval_xn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:31.721905+00:00
-- url     : https://prove2.me/theorems/5add21ee-13d9-4717-ab88-91ce317d46a2
-- title:
--   On DVR: aeval xn
-- statement:
--   The On DVR construction uses the aeval xn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L242-L247

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.OnDVR.aeval_xn (n : ℕ) (g : Polynomial (O0 p)) :
    aeval (xn p n) g = Ideal.Quotient.mk (towerIdeal p n) (C g) := by sorry
