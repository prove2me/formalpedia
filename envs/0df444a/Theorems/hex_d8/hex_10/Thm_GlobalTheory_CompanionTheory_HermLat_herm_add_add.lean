-- Prove2me | Theorems.hex_d8.hex_10.Thm_GlobalTheory_CompanionTheory_HermLat_herm_add_add
-- name    : GlobalTheory.CompanionTheory.HermLat.herm_add_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:58:57.228982+00:00
-- url     : https://prove2.me/theorems/d8108d7d-e254-4247-91c5-dcc46b3f8e01
-- title:
--   Herm Lat: herm add add
-- statement:
--   The Herm Lat construction uses the herm add add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PairingOfSandwichStatement.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PairingOfSandwichStatement.lean#L68-L71

import Mathlib
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_1b.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PairingOfSandwichStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.FlB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermLat
variable {L : Type} [NontriviallyNormedField L] {V : Type} [AddCommGroup V] [Module L V]
  {s : L →+* L} {h : V → V → L}

theorem GlobalTheory.CompanionTheory.HermLat.herm_add_add (hh : IsHerm s h) (u v : V) :
    h (u + v) (u + v) = h u u + (h u v + s (h u v)) + h v v := by sorry
