-- Prove2me | Theorems.hex_63.hex_f8.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_sum
-- name    : GlobalTheory.CM.HermSq.IsSumOfNorms.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:35:38.49713+00:00
-- url     : https://prove2.me/theorems/63f8d9d8-fc35-50ae-b352-87fdb5cbc09f
-- title:
--   Is Sum Of Norms: sum
-- statement:
--   The Is Sum Of Norms construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean#L50-L55

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermSq
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (br : R →+* R)
variable {br}

theorem GlobalTheory.CM.HermSq.IsSumOfNorms.sum {κ : Type} (s : Finset κ) {B : κ → M → M → R} (h : ∀ i, IsSumOfNorms br (B i)) :
    IsSumOfNorms br (fun x y => ∑ i ∈ s, B i x y) := by sorry
