-- Prove2me | Theorems.hex_c0.hex_9b.Thm_GlobalTheory_MomOne_FeUniq_intSer_C
-- name    : GlobalTheory.MomOne.FeUniq.intSer_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:37.769951+00:00
-- url     : https://prove2.me/theorems/c09bfa72-3caf-4ad9-88b4-821b6ca67111
-- title:
--   Fe Uniq: int Ser C
-- statement:
--   The Fe Uniq construction uses the int Ser C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L17-L22

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.FeUniq.intSer_C {c : ℂ_[q]} (hc : ‖c‖ ≤ 1) : Bd 1 (C c : ℂ_[q]⟦X⟧) := by sorry
