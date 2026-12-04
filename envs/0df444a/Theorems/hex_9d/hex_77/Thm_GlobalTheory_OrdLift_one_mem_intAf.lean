-- Prove2me | Theorems.hex_9d.hex_77.Thm_GlobalTheory_OrdLift_one_mem_intAf
-- name    : GlobalTheory.OrdLift.one_mem_intAf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:53.121174+00:00
-- url     : https://prove2.me/theorems/9d77f9dd-189b-58cc-b456-806d252be0e0
-- title:
--   Ord Lift: one mem int Af
-- statement:
--   The Ord Lift construction uses the one mem int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderCompletionSurjectiveFromIntegralAdeles.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderCompletionSurjectiveFromIntegralAdeles.lean#L14-L15

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_0c.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemIntA
import Definitions.hex_42.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderCompletionSurjectiveFromIntegralAdeles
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

theorem GlobalTheory.OrdLift.one_mem_intAf : (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) ∈ Formalism.MainNotions.StandardLattice.intAf F := by sorry
