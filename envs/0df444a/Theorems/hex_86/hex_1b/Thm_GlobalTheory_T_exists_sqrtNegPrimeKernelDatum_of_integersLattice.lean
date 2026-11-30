-- Prove2me | Theorems.hex_86.hex_1b.Thm_GlobalTheory_T_exists_sqrtNegPrimeKernelDatum_of_integersLattice
-- name    : GlobalTheory.T.exists_sqrtNegPrimeKernelDatum_of_integersLattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:00.438945+00:00
-- url     : https://prove2.me/theorems/861bd102-9f19-51ad-8b78-167a8163330e
-- title:
--   T: exists sqrt Neg Prime Kernel Datum of integers Lattice
-- statement:
--   The T construction uses the exists sqrt Neg Prime Kernel Datum of integers Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSqrtNegPrimeKernelDatumOfIntegersLatticeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSqrtNegPrimeKernelDatumOfIntegersLatticeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_eb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtNegPrimeKernelDatumOfIntegersLattice
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtNegPrimeKernelDatumOfIntegersLatticeStatement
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

theorem GlobalTheory.T.exists_sqrtNegPrimeKernelDatum_of_integersLattice : ∀ (p : ℕ) (L₀ : PeriodPair), p.Prime → p % 4 = 3 → 3 < p → IsIntegersLattice p L₀ → ∃ (L : PeriodPair) (t : ℂ), Datum p ℚ⟮(latticeCurve L₀).j⟯ L t ∧ (latticeCurve L).j = (latticeCurve L₀).j := by sorry
