-- Prove2me | Theorems.hex_70.hex_6c.Thm_RootFieldNumerics_PM_exists_rightInv
-- name    : RootFieldNumerics.PM.exists_rightInv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:51.250342+00:00
-- url     : https://prove2.me/theorems/706c89e6-1fa7-5689-b316-b6986bda0447
-- title:
--   PM: exists right Inv
-- statement:
--   The PM construction uses the exists right Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsRightInv.lean#L14-L31

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem RootFieldNumerics.PM.exists_rightInv {p q : ℕ} (Γ : Matrix (Fin p) (Fin p) ℂ) (Γ' : Matrix (Fin q) (Fin q) ℂ)
    (M : Matrix (Fin p) (Fin (p + q)) ℂ) (Q : Matrix (Fin q) (Fin (p + q)) ℂ)
    (h : Mᴴ * Γ * M - Qᵀ * Γ'ᵀ * Q.map (starRingEnd ℂ) = diagonal (fun a => (sigForm (p + q) p a : ℂ))) :
    ∃ L : Matrix (Fin (p + q)) (Fin p) ℂ, M * L = 1 := by sorry
