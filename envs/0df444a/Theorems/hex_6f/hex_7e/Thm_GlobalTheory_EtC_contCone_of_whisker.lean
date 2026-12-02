-- Prove2me | Theorems.hex_6f.hex_7e.Thm_GlobalTheory_EtC_contCone_of_whisker
-- name    : GlobalTheory.EtC.contCone_of_whisker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:25:01.372736+00:00
-- url     : https://prove2.me/theorems/6f7e56c9-2cb1-54ea-9736-169826fe360a
-- title:
--   Et C: cont Cone of whisker
-- statement:
--   The Et C construction uses the cont Cone of whisker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousOnConeOfWhisker.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousOnConeOfWhisker.lean#L7-L21

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_34.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousOnConeOfWhisker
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

theorem GlobalTheory.EtC.contCone_of_whisker : ∀ (R : Type) [CommRing R] (F : Shv R) (I : Type) [SmallCategory I] [IsCofiltered I] (I' : Type) [SmallCategory I'] [IsCofiltered I'] (L : I' ⥤ I) (G : I ⥤ Spc) (c : Cone G), (∀ i, ∃ i', Nonempty (L.obj i' ⟶ i)) → ContCone R F (c.whisker L) → ContCone R F c := by sorry
