-- Prove2me | Theorems.hex_7a.hex_9b.Thm_LateralTheory_CohomologicalPurity_DictPf_smap_sub
-- name    : LateralTheory.CohomologicalPurity.DictPf.smap_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:01.439395+00:00
-- url     : https://prove2.me/theorems/7a9b15cf-9893-50de-8e55-f65d4e29f3ae
-- title:
--   Dict Pf: smap sub
-- statement:
--   The Dict Pf construction uses the smap sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L73-L74

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf

theorem LateralTheory.CohomologicalPurity.DictPf.smap_sub {R : Type} [CommRing R] {G G' : Shv R} (g : G ⟶ G') {X : Scheme.{0}} (a b : Sec G X) :
    Sec.map g (a - b) = Sec.map g a - Sec.map g b := by sorry
