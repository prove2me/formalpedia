-- Prove2me | Theorems.hex_86.hex_7e.Thm_P2M_GlobalTheory_T_derivWeierstrassP_add_half_period__f5d027a6696b
-- name    : P2M_GlobalTheory_T_derivWeierstrassP_add_half_period__f5d027a6696b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:22.918368+00:00
-- url     : https://prove2.me/theorems/867efdf6-49e3-58dd-a78a-4bf815ed9d47
-- title:
--   P2 M Global Theory T deriv Weierstrass P add half period  f5d027a6696b: P2 M Global Theory T deriv Weierstrass P add half period  f5d027a6696b
-- statement:
--   The P2 M Global Theory T deriv Weierstrass P add half period  f5d027a6696b construction uses the P2 M Global Theory T deriv Weierstrass P add half period  f5d027a6696b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivWeierstrassPAddHalfPeriodStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivWeierstrassPAddHalfPeriodStatement.lean#L10-L11

import Mathlib
import Definitions.hex_55.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPAddHalfPeriod
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_72.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPAddHalfPeriodStatement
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

theorem P2M_GlobalTheory_T_derivWeierstrassP_add_half_period__f5d027a6696b : ∀ (L : PeriodPair) (a t : ℂ), a ∉ L.lattice → 2 * a ∈ L.lattice → t ∉ L.lattice → t + a ∉ L.lattice → L.derivWeierstrassP (t + a) * (L.weierstrassP t - L.weierstrassP a) ^ 2 = -(3 * L.weierstrassP a ^ 2 - L.g₂ / 4) * L.derivWeierstrassP t := by sorry

alias «GlobalTheory».«T».«derivWeierstrassP_add_half_period'» := P2M_GlobalTheory_T_derivWeierstrassP_add_half_period__f5d027a6696b
