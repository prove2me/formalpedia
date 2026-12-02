-- Prove2me | Theorems.hex_7b.hex_e8.Thm_GlobalTheory_EtC_PrimColim_exists_eq
-- name    : GlobalTheory.EtC.PrimColim.exists_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:24:55.616158+00:00
-- url     : https://prove2.me/theorems/7be8fb85-e89c-5306-9928-72623de066f2
-- title:
--   Prim Colim: exists eq
-- statement:
--   The Prim Colim construction uses the exists eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicPrimitiveRootsFilteredColimit.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclotomicPrimitiveRootsFilteredColimit.lean#L18-L28

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclotomicPrimitiveRootsFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimColim
variable {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}

theorem GlobalTheory.EtC.PrimColim.exists_eq (hc : IsColimit c) {j : J} (a b : D.obj j) (h : (c.ι.app j).hom a = (c.ι.app j).hom b) :
    ∃ (k : J) (f : j ⟶ k), (D.map f).hom a = (D.map f).hom b := by sorry
