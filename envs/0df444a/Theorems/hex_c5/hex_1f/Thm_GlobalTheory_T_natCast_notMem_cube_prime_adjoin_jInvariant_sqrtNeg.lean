-- Prove2me | Theorems.hex_c5.hex_1f.Thm_GlobalTheory_T_natCast_notMem_cube_prime_adjoin_jInvariant_sqrtNeg
-- name    : GlobalTheory.T.natCast_notMem_cube_prime_adjoin_jInvariant_sqrtNeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:39:42.399485+00:00
-- url     : https://prove2.me/theorems/c51faaf1-cbd4-5da7-b55d-3b86d73154a3
-- title:
--   T: nat Cast not Mem cube prime adjoin j Invariant sqrt Neg
-- statement:
--   The T construction uses the nat Cast not Mem cube prime adjoin j Invariant sqrt Neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCastNotMemCubePrimeAdjoinJInvariantSqrtNegStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCastNotMemCubePrimeAdjoinJInvariantSqrtNegStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastNotMemCubePrimeAdjoinJInvariantSqrtNeg
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_10.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastNotMemCubePrimeAdjoinJInvariantSqrtNegStatement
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

theorem GlobalTheory.T.natCast_notMem_cube_prime_adjoin_jInvariant_sqrtNeg : ∀ (p : ℕ) (L₀ : PeriodPair) [NumberField ℚ⟮(latticeCurve L₀).j⟯] (w : HeightOneSpectrum (𝓞 ℚ⟮(latticeCurve L₀).j⟯)), p.Prime → IsIntegersLattice p L₀ → (p : 𝓞 ℚ⟮(latticeCurve L₀).j⟯) ∉ w.asIdeal ^ 3 := by sorry
