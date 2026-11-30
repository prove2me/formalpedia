-- Prove2me | Theorems.hex_78.hex_ab.Thm_Formalism_WeaklyAdmissibleFiltrations_wachCol_len_transfer
-- name    : Formalism.WeaklyAdmissibleFiltrations.wachCol_len_transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T10:39:01.555019+00:00
-- url     : https://prove2.me/theorems/78ab1c3e-52b9-4b2d-89a7-0bc8eb2e4656
-- title:
--   Weakly Admissible Filtrations: wach Col len transfer
-- statement:
--   The Weakly Admissible Filtrations construction uses the wach Col len transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WeaklyAdmissibleFiltrations/CrystallineStableLifts/WachCol.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WeaklyAdmissibleFiltrations/CrystallineStableLifts/WachCol.lean#L13-L28

import Definitions.hex_43.hex_98.Def_Formalism_WeaklyAdmissibleFiltrations_CocyclesFunctorial
import Definitions.hex_c7.hex_69.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_WachCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations
open Module
variable {O X H : Type} [CommRing O] [AddCommGroup X] [Module O X] [AddCommGroup H] [Module O H]

theorem Formalism.WeaklyAdmissibleFiltrations.wachCol_len_transfer (N I : Submodule O X) (f : N →ₗ[O] H) (Hf S : Submodule O H)
    (hr : LinearMap.range f = Hf) (hI : I.comap N.subtype = S.comap f) :
    Module.length O (↥N ⧸ I.comap N.subtype) = Module.length O (↥Hf ⧸ S.comap Hf.subtype) := by sorry
