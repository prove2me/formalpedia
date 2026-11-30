-- Prove2me | Theorems.hex_77.hex_4d.Thm_P2M_GlobalTheory_T_prod_derivWeierstrassP_kerReps_pow_four_mul__322d868e8025
-- name    : P2M_GlobalTheory_T_prod_derivWeierstrassP_kerReps_pow_four_mul__322d868e8025
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:07:36.983633+00:00
-- url     : https://prove2.me/theorems/774d9dd7-7243-511e-ab7d-9a84fe4d17ef
-- title:
--   P2 M Global Theory T prod deriv Weierstrass P ker Reps pow four mul  322d868e8025: P2 M Global Theory T prod deriv Weierstrass P ker Reps pow four mul  322d868e8025
-- statement:
--   The P2 M Global Theory T prod deriv Weierstrass P ker Reps pow four mul  322d868e8025 construction uses the P2 M Global Theory T prod deriv Weierstrass P ker Reps pow four mul  322d868e8025 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPKerRepsPowFourMulStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPKerRepsPowFourMulStatement.lean#L10-L11

import Mathlib
import Definitions.hex_75.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPKerRepsPowFourMul
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_6f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPKerRepsPowFourMulStatement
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

theorem P2M_GlobalTheory_T_prod_derivWeierstrassP_kerReps_pow_four_mul__322d868e8025 : ∀ (L : PeriodPair) (α : ℂ) (S : Finset ℂ), α ≠ 0 → MulStable L α → IsKerReps L α S → Even S.card → (∏ t ∈ S, L.derivWeierstrassP t) ^ 4 * α ^ 12 = (latticeCurve L).Δ ^ S.card := by sorry

alias «GlobalTheory».«T».«prod_derivWeierstrassP_kerReps_pow_four_mul'» := P2M_GlobalTheory_T_prod_derivWeierstrassP_kerReps_pow_four_mul__322d868e8025
