-- Prove2me | Theorems.hex_d5.hex_d8.Thm_GlobalTheory_LocGL_map_mem_unipRad_of_ringHom
-- name    : GlobalTheory.LocGL.map_mem_unipRad_of_ringHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:13:06.760781+00:00
-- url     : https://prove2.me/theorems/d5d8dfc6-9cc2-544a-b6b2-e933f216f7df
-- title:
--   Loc GL: map mem unip Rad of ring Hom
-- statement:
--   The Loc GL construction uses the map mem unip Rad of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalCompGeneralLinearGroupMapOfFieldE.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalCompGeneralLinearGroupMapOfFieldE.lean#L15-L23

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_64.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalCompGeneralLinearGroupMapOfFieldE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.PRep
open GlobalTheory GlobalTheory.LocGL
variable {R S : Type} [CommRing R] [CommRing S] {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]

theorem GlobalTheory.LocGL.map_mem_unipRad_of_ringHom (f : R →+* S) {e : (Σ a, m a) ≃ n} {g : GL n R} (hg : g ∈ unipRad R e) :
    GeneralLinearGroup.map f g ∈ unipRad S e := by sorry
