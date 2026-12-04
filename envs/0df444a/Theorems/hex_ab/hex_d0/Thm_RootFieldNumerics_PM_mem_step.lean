-- Prove2me | Theorems.hex_ab.hex_d0.Thm_RootFieldNumerics_PM_mem_step
-- name    : RootFieldNumerics.PM.mem_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:13.0956+00:00
-- url     : https://prove2.me/theorems/abd05533-7d1d-5352-8f4a-62ad58e3109f
-- title:
--   PM: mem step
-- statement:
--   The PM construction uses the mem step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L175-L176

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.PM

theorem RootFieldNumerics.PM.mem_step {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ} (x : Fin m → W) (i : Fin m) : x i ∈ flagStep ℂ x m := by sorry
