-- Prove2me | Theorems.hex_ad.hex_55.Thm_P2M_GlobalTheory_T_modelAt_shortTwist_four_mul_add_one__163dc989e714
-- name    : P2M_GlobalTheory_T_modelAt_shortTwist_four_mul_add_one__163dc989e714
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:15.48523+00:00
-- url     : https://prove2.me/theorems/ad55d6b1-d955-5b95-862b-28e77610996b
-- title:
--   P2 M Global Theory T model At short Twist four mul add one  163dc989e714: P2 M Global Theory T model At short Twist four mul add one  163dc989e714
-- statement:
--   The P2 M Global Theory T model At short Twist four mul add one  163dc989e714 construction uses the P2 M Global Theory T model At short Twist four mul add one  163dc989e714 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelAtShortTwistFourMulAddOneStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelAtShortTwistFourMulAddOneStatement.lean#L10-L11

import Mathlib
import Definitions.hex_7c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortTwistFourMulAddOne
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelAtShortTwistFourMulAddOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_modelAt_shortTwist_four_mul_add_one__163dc989e714 : ∀ (V : ValuationSubring ℂ) (F : IntermediateField ℚ ℂ) (a₄ a₆ D : ℂ) (k : ℤ), a₄ ∈ F → a₆ ∈ F → ModelAt V F ⟨0, 0, 0, a₄, a₆⟩ D → ModelAt V F (shortTwist (4 * (k : ℂ) + 1) a₄ a₆) ((4 * (k : ℂ) + 1) ^ 6 * D) := by sorry

alias «GlobalTheory».«T».«modelAt_shortTwist_four_mul_add_one'» := P2M_GlobalTheory_T_modelAt_shortTwist_four_mul_add_one__163dc989e714
