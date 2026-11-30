-- Prove2me | Theorems.hex_d9.hex_3d.Thm_LateralTheory_CohomologicalPurity_DictPf_cls_surj
-- name    : LateralTheory.CohomologicalPurity.DictPf.cls_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:15.874285+00:00
-- url     : https://prove2.me/theorems/d93d46d1-e284-48a8-bc36-0b6e9f4bcc2e
-- title:
--   Dict Pf: cls surj
-- statement:
--   The Dict Pf construction uses the cls surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L187-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L187-L227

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
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
include hD hE hP hB

theorem LateralTheory.CohomologicalPurity.DictPf.cls_surj {X : Scheme.{0}} (U : X.Opens) : Function.Surjective (cls hD hE hP hB q n i U) := by sorry
