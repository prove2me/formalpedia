-- Prove2me | Theorems.hex_4f.hex_ef.Thm_GlobalTheory_BiprodPush_cpush_sum
-- name    : GlobalTheory.BiprodPush.cpush_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:10.639566+00:00
-- url     : https://prove2.me/theorems/4fef2dac-32dc-59f4-a8b4-d1e48c059461
-- title:
--   Biprod Push: cpush sum
-- statement:
--   The Biprod Push construction uses the cpush sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiproductChainMapOfInjectiveFamily.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiproductChainMapOfInjectiveFamily.lean#L49-L51

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiproductChainMapOfInjectiveFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.BiprodPush
variable {R : Type} [CommRing R]

theorem GlobalTheory.BiprodPush.cpush_sum (K : Cx R) {I J : Cx R} {ι : Type} (s : Finset ι) (f : ι → (I ⟶ J)) (n : ℤ) (x : CohomologyClass K I n) :
    cpush K (∑ j ∈ s, f j) n x = ∑ j ∈ s, cpush K (f j) n x := by sorry
