-- Prove2me | Theorems.hex_5f.hex_02.Thm_P2M_GlobalTheory_EtC_ClsBasic___cls_8fbd90597fa7
-- name    : P2M_GlobalTheory_EtC_ClsBasic___cls_8fbd90597fa7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:55:04.372407+00:00
-- url     : https://prove2.me/theorems/5f024dc2-0a84-50e9-9d64-dc1c0bce2ae2
-- title:
--   P2 M Global Theory Et C Cls Basic   cls 8fbd90597fa7: P2 M Global Theory Et C Cls Basic   cls 8fbd90597fa7
-- statement:
--   The P2 M Global Theory Et C Cls Basic   cls 8fbd90597fa7 construction uses the P2 M Global Theory Et C Cls Basic   cls 8fbd90597fa7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialCochainClassesBasicProperties.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimplicialCochainClassesBasicProperties.lean#L59-L72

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

theorem P2M_GlobalTheory_EtC_ClsBasic___cls_8fbd90597fa7 {E : Spc} {F : Shv R} {n : ℕ} (s : (free R).obj (E.obj (op ⦋n⦌)) ⟶ F) :
    δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (Cochain.single (p := -(n : ℤ)) (q := 0) ((chainsXIso R E n).hom ≫ s ≫ resι R F) n) =
      (((n + 1 : ℕ) : ℤ)).negOnePow • Cochain.single (p := -((n + 1 : ℕ) : ℤ)) (q := 0)
        ((chainsXIso R E (n + 1)).hom ≫ cobd s ≫ resι R F) ((n + 1 : ℕ) : ℤ) := by sorry

alias «GlobalTheory».«EtC».«ClsBasic».«δ_cls» := P2M_GlobalTheory_EtC_ClsBasic___cls_8fbd90597fa7
