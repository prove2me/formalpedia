-- Prove2me | Theorems.hex_4c.hex_31.Thm_GlobalTheory_CompanionTheory_CartanU_ind_antitone
-- name    : GlobalTheory.CompanionTheory.CartanU.ind_antitone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T11:31:00.217782+00:00
-- url     : https://prove2.me/theorems/4c31ea4a-391c-4be1-8bd0-bf8d10001944
-- title:
--   Cartan U: ind antitone
-- statement:
--   The Cartan U construction uses the ind antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsometricLatticeCongruenceSubgroups.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsometricLatticeCongruenceSubgroups.lean#L147-L150

import Mathlib
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_3c.hex_f3.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_InhabitedFinite
import Definitions.hex_91.hex_99.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsometricLatticeCongruenceSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.FlB CompanionTheory.Rg.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CartanU

theorem GlobalTheory.CompanionTheory.CartanU.ind_antitone {l : ℕ} (i : Fin l) : Antitone (ind i) := by sorry
