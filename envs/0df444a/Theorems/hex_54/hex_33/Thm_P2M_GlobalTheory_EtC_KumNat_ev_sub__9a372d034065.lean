-- Prove2me | Theorems.hex_54.hex_33.Thm_P2M_GlobalTheory_EtC_KumNat_ev_sub__9a372d034065
-- name    : P2M_GlobalTheory_EtC_KumNat_ev_sub__9a372d034065
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:20.595682+00:00
-- url     : https://prove2.me/theorems/5433ed62-64c2-5630-9d10-621da61680b8
-- title:
--   P2 M Global Theory Et C Kum Nat ev sub  9a372d034065: P2 M Global Theory Et C Kum Nat ev sub  9a372d034065
-- statement:
--   The P2 M Global Theory Et C Kum Nat ev sub  9a372d034065 construction uses the P2 M Global Theory Et C Kum Nat ev sub  9a372d034065 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerClassOfUnitCocycleNaturalAdditive.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerClassOfUnitCocycleNaturalAdditive.lean#L17-L18

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_80.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.KumNat
open ClsSpec

theorem P2M_GlobalTheory_EtC_KumNat_ev_sub__9a372d034065 {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n) (p s h U x) :
    ev (α - β) p s h U x = ev α p s h U x - ev β p s h U x := by sorry

alias «GlobalTheory».«EtC».«KumNat».«ev_sub'» := P2M_GlobalTheory_EtC_KumNat_ev_sub__9a372d034065
