-- Prove2me | Theorems.hex_a0.hex_c3.Thm_LateralTheory_CohomologicalPurity_DictPf_cls_nat
-- name    : LateralTheory.CohomologicalPurity.DictPf.cls_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:50.509915+00:00
-- url     : https://prove2.me/theorems/a0c38765-e86d-5e92-800e-f061e97029c6
-- title:
--   Dict Pf: cls nat
-- statement:
--   The Dict Pf construction uses the cls nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L247-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L247-L266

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

theorem LateralTheory.CohomologicalPurity.DictPf.cls_nat {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U)
    (a : Cl.Zc (KK q i) U n) (a' : Cl.Zc (KK q i) U' n) (ha : a'.1 = Sec.res f a.1) :
    Hs.pull q (opnMap f U' U h) n i (cls hD hE hP hB q n i U a) = cls hD hE hP hB q n i U' a' := by sorry
