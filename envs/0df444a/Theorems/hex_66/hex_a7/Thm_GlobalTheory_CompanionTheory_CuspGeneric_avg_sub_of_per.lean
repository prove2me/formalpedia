-- Prove2me | Theorems.hex_66.hex_a7.Thm_GlobalTheory_CompanionTheory_CuspGeneric_avg_sub_of_per
-- name    : GlobalTheory.CompanionTheory.CuspGeneric.avg_sub_of_per
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:17:17.92521+00:00
-- url     : https://prove2.me/theorems/66a7e716-8dcf-5744-a6c8-1f91663684e0
-- title:
--   Cusp Generic: avg sub of per
-- statement:
--   The Cusp Generic construction uses the avg sub of per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AvgSubOfPer.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AvgSubOfPer.lean#L9-L20

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodic
import Definitions.hex_b1.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgSubOfPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGeneric

theorem GlobalTheory.CompanionTheory.CuspGeneric.avg_sub_of_per : ∀ {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (Γ : AddSubgroup G), IsCoLat Γ → ∀ (Φ Φ' : G → ℂ), Per Γ Φ → Per Γ Φ' →
    avg Γ (fun x => Φ x - Φ' x) = avg Γ Φ - avg Γ Φ' := by sorry
