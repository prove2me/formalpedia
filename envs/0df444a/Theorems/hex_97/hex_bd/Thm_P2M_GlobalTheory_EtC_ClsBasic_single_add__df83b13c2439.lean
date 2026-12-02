-- Prove2me | Theorems.hex_97.hex_bd.Thm_P2M_GlobalTheory_EtC_ClsBasic_single_add__df83b13c2439
-- name    : P2M_GlobalTheory_EtC_ClsBasic_single_add__df83b13c2439
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:55:12.368874+00:00
-- url     : https://prove2.me/theorems/97bdf5fd-29df-5999-a9e3-b8dcaa5a35e7
-- title:
--   P2 M Global Theory Et C Cls Basic single add  df83b13c2439: P2 M Global Theory Et C Cls Basic single add  df83b13c2439
-- statement:
--   The P2 M Global Theory Et C Cls Basic single add  df83b13c2439 construction uses the P2 M Global Theory Et C Cls Basic single add  df83b13c2439 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialCochainClassesBasicProperties.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialCochainClassesBasicProperties.lean#L10-L18

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ClsBasic
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ClsBasic_single_add__df83b13c2439 {C : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ} {p q : ℤ}
    (f g : K.X p ⟶ L.X q) (n : ℤ) : Cochain.single (f + g) n = Cochain.single f n + Cochain.single g n := by sorry

alias «GlobalTheory».«EtC».«ClsBasic».«single_add'» := P2M_GlobalTheory_EtC_ClsBasic_single_add__df83b13c2439
