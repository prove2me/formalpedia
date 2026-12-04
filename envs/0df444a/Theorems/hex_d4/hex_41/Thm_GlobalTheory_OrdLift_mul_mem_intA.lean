-- Prove2me | Theorems.hex_d4.hex_41.Thm_GlobalTheory_OrdLift_mul_mem_intA
-- name    : GlobalTheory.OrdLift.mul_mem_intA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:47:14.218192+00:00
-- url     : https://prove2.me/theorems/d4410ae8-585d-57d7-829e-68ac48526aeb
-- title:
--   Ord Lift: mul mem int A
-- statement:
--   The Ord Lift construction uses the mul mem int A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderCompletionSurjectiveFromIntegralAdeles.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderCompletionSurjectiveFromIntegralAdeles.lean#L17-L19

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_0c.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemIntA
import Definitions.hex_42.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdeles
import Theorems.hex_84.hex_bb.Thm_UpperTheory_Reformulated_B_Uc13_mul_mem_intA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OrdLift
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.OrdLift.mul_mem_intA {x y : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E} (hx : x ∈ GlobalTheory.PlaceComp.intA F E)
    (hy : y ∈ GlobalTheory.PlaceComp.intA F E) : x * y ∈ GlobalTheory.PlaceComp.intA F E := by sorry
