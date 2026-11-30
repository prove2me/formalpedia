-- Prove2me | Theorems.hex_9d.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPeriodsModel_P_injective
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.P_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:19.258959+00:00
-- url     : https://prove2.me/theorems/9df25f87-25c1-492a-9f9a-c418daf8d4ec
-- title:
--   Log Periods Model: P injective
-- statement:
--   The Log Periods Model construction uses the P injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/PInjective.lean#L126-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/PInjective.lean#L126-L136

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel
open Matrix Metric GroundTheory.Heights₂.Heights.Regular

theorem GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.P_injective {n a g : ℕ} {Λ : Type} [AddCommGroup Λ] (L : LogPeriods n a g Λ)
    {w : Fin n → ℂ} (hw : w ∈ logCover L.a_le) : Function.Injective (L.P w) := by sorry
