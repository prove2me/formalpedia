-- Prove2me | Theorems.hex_ad.hex_15.Thm_GlobalTheory_EtC_etFF_filtered_colimit_finiteType
-- name    : GlobalTheory.EtC.etFF_filtered_colimit_finiteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:28.58937+00:00
-- url     : https://prove2.me/theorems/ad15a4c5-f560-5419-a453-645616501c2b
-- title:
--   Et C: et FF filtered colimit finite Type
-- statement:
--   The Et C construction uses the et FF filtered colimit finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatFilteredColimitFiniteType.lean#L122-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatFilteredColimitFiniteType.lean#L122-L139

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitFiniteTypeIntRings
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
import Definitions.hex_1a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatDescendsOfIsColimitStatement
import Definitions.hex_34.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatFilteredColimitFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory.EtFFApprox

theorem GlobalTheory.EtC.etFF_filtered_colimit_finiteType : ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ Arrow CommRingCat.{0}) (ι : D ⟶ (Functor.const J).obj (Arrow.mk g)), Nonempty (IsColimit (Cocone.mk (Arrow.mk g) ι)) ∧ ∀ j, EtFF (D.obj j).hom ∧ Algebra.FiniteType ℤ (D.obj j).left ∧ Algebra.FiniteType ℤ (D.obj j).right := by sorry
