-- Prove2me | Theorems.hex_b2.hex_5e.Thm_GlobalTheory_FinExt_comp_eq_of_fac
-- name    : GlobalTheory.FinExt.comp_eq_of_fac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:10.413415+00:00
-- url     : https://prove2.me/theorems/b25edc30-a38d-53b9-94bc-18f02e109b26
-- title:
--   Fin Ext: comp eq of fac
-- statement:
--   The Fin Ext construction uses the comp eq of fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteType.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreservesFilteredColimitsIsoOnFiniteType.lean#L14-L27

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_48.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeIntHomFilteredColimit
import Definitions.hex_60.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreservesFilteredColimitsIsoOnFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.FinExt
variable {H : Type*} [Category H] {G : finTypeZ.FullSubcategory ⥤ H}
  (E : finTypeZ.ι.LeftExtension G)

theorem GlobalTheory.FinExt.comp_eq_of_fac {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
    {c : Cocone D} (hc : IsColimit c) (s : Cocone (D ⋙ E.right))
    (X : finTypeZ.FullSubcategory) {j j' : J} (ψ : finTypeZ.ι.obj X ⟶ D.obj j)
    (ψ' : finTypeZ.ι.obj X ⟶ D.obj j') (h : ψ ≫ c.ι.app j = ψ' ≫ c.ι.app j') :
    E.hom.app X ≫ E.right.map ψ ≫ s.ι.app j = E.hom.app X ≫ E.right.map ψ' ≫ s.ι.app j' := by sorry
