-- Prove2me | Theorems.hex_76.hex_04.Thm_LateralTheory_CohomologicalPurity_DictPf_eD_n
-- name    : LateralTheory.CohomologicalPurity.DictPf.eD_n
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:01.477763+00:00
-- url     : https://prove2.me/theorems/76049ecc-59c6-56bb-9676-3eae69afd99b
-- title:
--   Dict Pf: e D n
-- statement:
--   The Dict Pf construction uses the e D n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPf.lean#L114-L116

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

theorem LateralTheory.CohomologicalPurity.DictPf.eD_n {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U) :
    disc.map (Qmap f U' U h) ≫ (eD hB U).hom = (eD hB U').hom ≫ dbl.map (opnMap f U' U h) := by sorry
