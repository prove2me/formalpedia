-- Prove2me | Theorems.hex_9d.hex_e6.Thm_RootFieldNumerics_PM_sum_frame
-- name    : RootFieldNumerics.PM.sum_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:50.027609+00:00
-- url     : https://prove2.me/theorems/9de6d6b1-3435-58b4-8389-33d6ae0ba2e7
-- title:
--   PM: sum frame
-- statement:
--   The PM construction uses the sum frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L169-L173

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

theorem RootFieldNumerics.PM.sum_frame {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ} (x : Fin m → W) (U : Matrix (Fin m) (Fin m) ℂ)
    (c : Fin m → ℂ) : ∑ j, c j • ∑ i, U i j • x i = ∑ i, (U *ᵥ c) i • x i := by sorry
