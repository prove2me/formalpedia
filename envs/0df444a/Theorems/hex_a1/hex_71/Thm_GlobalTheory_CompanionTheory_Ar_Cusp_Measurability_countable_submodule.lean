-- Prove2me | Theorems.hex_a1.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Measurability_countable_submodule
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Measurability.countable_submodule
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:45.194573+00:00
-- url     : https://prove2.me/theorems/a1714515-ef2c-5732-9430-fff0b4429ece
-- title:
--   Measurability: countable submodule
-- statement:
--   The Measurability construction uses the countable submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MeasurableCuspWeightFamily.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MeasurableCuspWeightFamily.lean#L8-L18

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_95.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasurableCuspWeightFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Measurability

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Measurability.countable_submodule (A : Type) [Ring A] (Λ : Type) [AddCommGroup Λ] [Module A Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] : Countable (Submodule A Λ) := by sorry
