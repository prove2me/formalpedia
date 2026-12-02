-- Prove2me | Theorems.hex_ba.hex_17.Thm_GlobalTheory_T_exists_filtered_colimit_of_etale_of_indEt
-- name    : GlobalTheory.T.exists_filtered_colimit_of_etale_of_indEt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:36:58.104824+00:00
-- url     : https://prove2.me/theorems/ba17f009-df36-53ca-b211-2aebbf1bcc17
-- title:
--   T: exists filtered colimit of etale of ind Et
-- statement:
--   The T construction uses the exists filtered colimit of etale of ind Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFilteredColimitEtaleOfIndEtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFilteredColimitEtaleOfIndEtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_37.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitEtaleOfIndEt
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ed.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitEtaleOfIndEtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_filtered_colimit_of_etale_of_indEt : ∀ (A O : Type) [CommRing A] [CommRing O] [Algebra A O], IndEt A O → ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ Under (CommRingCat.of A)) (ι : D ⟶ (Functor.const J).obj (Under.mk (CommRingCat.ofHom (algebraMap A O)))), Nonempty (IsColimit (Cocone.mk _ ι)) ∧ ∀ j, (D.obj j).hom.hom.Etale := by sorry
