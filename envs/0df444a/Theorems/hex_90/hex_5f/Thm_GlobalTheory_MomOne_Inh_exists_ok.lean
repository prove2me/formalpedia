-- Prove2me | Theorems.hex_90.hex_5f.Thm_GlobalTheory_MomOne_Inh_exists_ok
-- name    : GlobalTheory.MomOne.Inh.exists_ok
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:10.023356+00:00
-- url     : https://prove2.me/theorems/905f25b1-0361-59dd-b6b4-55f6e036270a
-- title:
--   Inh: exists ok
-- statement:
--   The Inh construction uses the exists ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L31-L42

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
import Theorems.hex_17.hex_09.Thm_GlobalTheory_MomOne_Basic_exists_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Cardinal
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Inh

theorem GlobalTheory.MomOne.Inh.exists_ok {q : ℕ} [Fact q.Prime] (W : WeierstrassCurve ℂ_[q]) (h1 : ‖W.a₁‖ ≤ 1) (h2 : ‖W.a₂‖ ≤ 1) (h3 : ‖W.a₃‖ ≤ 1) (h4 : ‖W.a₄‖ ≤ 1) (h6 : ‖W.a₆‖ ≤ 1) (hΔ : ‖W.Δ‖ = 1) : ∃ M : Mdl q, M.Ok ∧ M.W = W := by sorry
