-- Prove2me | Theorems.hex_a4.hex_6e.Thm_RootFieldNumerics_PM_flagStep_le
-- name    : RootFieldNumerics.PM.flagStep_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:07.161407+00:00
-- url     : https://prove2.me/theorems/a46e814c-110f-5a5c-bdc0-791bc7670f09
-- title:
--   PM: flag Step le
-- statement:
--   The PM construction uses the flag Step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L53-L65

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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

theorem RootFieldNumerics.PM.flagStep_le {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ} (x : Fin m → W) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U.BlockTriangular id) (k : ℕ) : flagStep ℂ (fun j => ∑ i, U i j • x i) k ≤ flagStep ℂ x k := by sorry
