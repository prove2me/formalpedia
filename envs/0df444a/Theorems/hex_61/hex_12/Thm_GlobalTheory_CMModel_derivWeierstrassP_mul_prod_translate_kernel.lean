-- Prove2me | Theorems.hex_61.hex_12.Thm_GlobalTheory_CMModel_derivWeierstrassP_mul_prod_translate_kernel
-- name    : GlobalTheory.CMModel.derivWeierstrassP_mul_prod_translate_kernel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:26:42.65488+00:00
-- url     : https://prove2.me/theorems/611209bc-7621-5b29-8d0b-4fd35c44a071
-- title:
--   CMModel: deriv Weierstrass P mul prod translate kernel
-- statement:
--   The CMModel construction uses the deriv Weierstrass P mul prod translate kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivWeierstrassPMulProdTranslateKernel.lean#L15-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivWeierstrassPMulProdTranslateKernel.lean#L15-L86

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoCubeMulDerivWeierstrassPNegTwoStatement
import Definitions.hex_09.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOddEllipticOfTendstoStatement
import Definitions.hex_ee.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdKernelMultiplierTranslateNegStatement
import Definitions.hex_b0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPMulProdTranslateKernel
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
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.derivWeierstrassP_mul_prod_translate_kernel :
    ∀ (L : PeriodPair) (α : ℂ) (S : Finset ℂ), α ≠ 0 → Formalism.L2.Th1.F.MulStable L α → IsKerReps L α S →
      Even S.card → ∀ z, α * z ∉ L.lattice →
      L.derivWeierstrassP z * ∏ t ∈ S, L.derivWeierstrassP (z + t)
        = (∏ t ∈ S, L.derivWeierstrassP t) * α ^ 3 * L.derivWeierstrassP (α * z) := by sorry
