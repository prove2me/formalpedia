-- Prove2me | Theorems.hex_be.hex_10.Thm_LateralTheory_E_LeafExcPf_mono_freePresheaf_map
-- name    : LateralTheory.E.LeafExcPf.mono_freePresheaf_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:03.241305+00:00
-- url     : https://prove2.me/theorems/be10424d-a5f7-57f8-ae22-5f771da34468
-- title:
--   Leaf Exc Pf: mono free Presheaf map
-- statement:
--   The Leaf Exc Pf construction uses the mono free Presheaf map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L10-L17

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafExcPf.mono_freePresheaf_map {X Y : PSh} (g : X ⟶ Y) [Mono g] : Mono ((freeP R).map g) := by sorry
