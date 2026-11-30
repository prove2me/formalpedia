-- Prove2me | Theorems.hex_b6.hex_b9.Thm_GlobalTheory_BiprodPush_cpush_id
-- name    : GlobalTheory.BiprodPush.cpush_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:13.103471+00:00
-- url     : https://prove2.me/theorems/b6b91c27-cd84-5022-94da-4edea943e645
-- title:
--   Biprod Push: cpush id
-- statement:
--   The Biprod Push construction uses the cpush id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiproductChainMapOfInjectiveFamily.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiproductChainMapOfInjectiveFamily.lean#L36-L42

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

theorem GlobalTheory.BiprodPush.cpush_id (K : Cx R) {I : Cx R} (n : ℤ) (x : CohomologyClass K I n) :
    cpush K (𝟙 I) n x = x := by sorry
