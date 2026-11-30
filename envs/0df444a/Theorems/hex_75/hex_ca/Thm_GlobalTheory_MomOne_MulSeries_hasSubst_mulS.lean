-- Prove2me | Theorems.hex_75.hex_ca.Thm_GlobalTheory_MomOne_MulSeries_hasSubst_mulS
-- name    : GlobalTheory.MomOne.MulSeries.hasSubst_mulS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:36:19.704806+00:00
-- url     : https://prove2.me/theorems/75ca2d0a-0633-4514-9b39-f841a74ecdce
-- title:
--   Mul Series: has Subst mul S
-- statement:
--   The Mul Series construction uses the has Subst mul S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean#L36-L37

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.MulSeries.hasSubst_mulS (a : ℤ_[q]) : HasSubst (mulS a : ℂ_[q]⟦X⟧) := by sorry
