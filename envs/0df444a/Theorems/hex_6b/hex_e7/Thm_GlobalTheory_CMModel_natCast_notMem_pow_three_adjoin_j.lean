-- Prove2me | Theorems.hex_6b.hex_e7.Thm_GlobalTheory_CMModel_natCast_notMem_pow_three_adjoin_j
-- name    : GlobalTheory.CMModel.natCast_notMem_pow_three_adjoin_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:45.423157+00:00
-- url     : https://prove2.me/theorems/6be72525-1581-5176-8855-29d56d67f097
-- title:
--   CMModel: nat Cast not Mem pow three adjoin j
-- statement:
--   The CMModel construction uses the nat Cast not Mem pow three adjoin j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCastNotMemCubePrimeAdjoinJInvariantSqrtNeg.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCastNotMemCubePrimeAdjoinJInvariantSqrtNeg.lean#L35-L57

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_c9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HcfjHolds
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNatCastMemPowOfRingHomStatement
import Definitions.hex_88.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatPrimeNotMemPrimeCubeOfIsUnramifiedAtStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastNotMemCubePrimeAdjoinJInvariantSqrtNeg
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

theorem GlobalTheory.CMModel.natCast_notMem_pow_three_adjoin_j : ∀ (p : ℕ) (L₀ : PeriodPair)
    [NumberField ℚ⟮(latticeCurve L₀).j⟯] (w : HeightOneSpectrum (𝓞 ℚ⟮(latticeCurve L₀).j⟯)),
    p.Prime → IsIntegersLattice p L₀ → (p : 𝓞 ℚ⟮(latticeCurve L₀).j⟯) ∉ w.asIdeal ^ 3 := by sorry
