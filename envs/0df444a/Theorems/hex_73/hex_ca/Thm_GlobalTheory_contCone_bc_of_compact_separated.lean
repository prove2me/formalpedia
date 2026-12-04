-- Prove2me | Theorems.hex_73.hex_ca.Thm_GlobalTheory_contCone_bc_of_compact_separated
-- name    : GlobalTheory.contCone_bc_of_compact_separated
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:35.983781+00:00
-- url     : https://prove2.me/theorems/73ca50c1-8186-5e9e-9158-008e2f523243
-- title:
--   Global Theory: cont Cone bc of compact separated
-- statement:
--   The Global Theory construction uses the cont Cone bc of compact separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousBaseChangeQcqs.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousBaseChangeQcqs.lean#L11-L22

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_28.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleSurjective
import Definitions.hex_81.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityBaseChangeAffineCofilteredLimitStatement
import Definitions.hex_ac.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousConeDescendsEtaleSurjectiveStatement
import Definitions.hex_4d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeQcqs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.contCone_bc_of_compact_separated (R : Type) [CommRing R] (F : Shv R) (hF : Finitary F)
    (S : Scheme.{0}) (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G)
    (hc : IsLimit c) (hG : ∀ i, IsAffineHom (G.obj i).hom) (W : Scheme.{0}) (r : W ⟶ S)
    [CompactSpace W] [W.IsSeparated] : ContCone R F ((bc (sch.map r)).mapCone c) := by sorry
