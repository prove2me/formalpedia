-- Prove2me | Theorems.hex_53.hex_84.Thm_GlobalTheory_MomOne_FeUniq_subst_C_eq
-- name    : GlobalTheory.MomOne.FeUniq.subst_C_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:35.880209+00:00
-- url     : https://prove2.me/theorems/53845cd4-001f-4118-bff4-e2d9cd3d39d9
-- title:
--   Fe Uniq: subst C eq
-- statement:
--   The Fe Uniq construction uses the subst C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L106-L108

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

theorem GlobalTheory.MomOne.FeUniq.subst_C_eq {h : ℂ_[q]⟦X⟧} (hs : HasSubst h) (c : ℂ_[q]) :
    (PowerSeries.subst h (C c : ℂ_[q]⟦X⟧) : ℂ_[q]⟦X⟧) = C c := by sorry
