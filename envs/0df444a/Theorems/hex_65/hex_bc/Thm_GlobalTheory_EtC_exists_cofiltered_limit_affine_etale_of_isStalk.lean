-- Prove2me | Theorems.hex_65.hex_bc.Thm_GlobalTheory_EtC_exists_cofiltered_limit_affine_etale_of_isStalk
-- name    : GlobalTheory.EtC.exists_cofiltered_limit_affine_etale_of_isStalk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:06.515308+00:00
-- url     : https://prove2.me/theorems/65bc08ab-cce9-5080-bec8-07b14b778679
-- title:
--   Et C: exists cofiltered limit affine etale of is Stalk
-- statement:
--   The Et C construction uses the exists cofiltered limit affine etale of is Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCofilteredLimitAffineEtaleOfIsStalk.lean#L9-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCofilteredLimitAffineEtaleOfIsStalk.lean#L9-L43

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ed.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitEtaleOfIndEtStatement
import Definitions.hex_73.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCofilteredLimitAffineEtaleOfIsStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.exists_cofiltered_limit_affine_etale_of_isStalk : ∀ (S : Scheme.{0}) (O : Type) [CommRing O] (s : Spec (CommRingCat.of O) ⟶ S), IsStalk O s → ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (G : I ⥤ Over S) (π : (Functor.const I).obj (Over.mk s) ⟶ G), Nonempty (IsLimit (Cone.mk _ π)) ∧ ∀ i, IsAffine (G.obj i).left ∧ Etale (G.obj i).hom := by sorry
