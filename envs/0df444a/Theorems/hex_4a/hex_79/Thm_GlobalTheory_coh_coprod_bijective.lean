-- Prove2me | Theorems.hex_4a.hex_79.Thm_GlobalTheory_coh_coprod_bijective
-- name    : GlobalTheory.coh_coprod_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T14:50:16.386714+00:00
-- url     : https://prove2.me/theorems/4a79c56d-9d09-57ef-91d2-925cdc82bdfc
-- title:
--   Global Theory: coh coprod bijective
-- statement:
--   The Global Theory construction uses the coh coprod bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyCoprodSchemesBijective.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCohomologyCoprodSchemesBijective.lean#L10-L15

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafPresheafOverCoproductEqSumStatement
import Definitions.hex_9e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyLevelwiseCoproductBijectiveStatement
import Definitions.hex_aa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyCoprodSchemesBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.coh_coprod_bijective : ∀ (R : Type) [CommRing R] (F : Shv R) (U : Scheme.{0}) (ι : Type) (V : ι → Scheme.{0}) (j : ∀ i, V i ⟶ U), IsColimit (Cofan.mk U j) → ∀ n : ℤ, Function.Bijective (fun (x : H R (sch.obj U) F n) (i : ι) => pull R (sch.map (j i)) F n x) := by sorry
