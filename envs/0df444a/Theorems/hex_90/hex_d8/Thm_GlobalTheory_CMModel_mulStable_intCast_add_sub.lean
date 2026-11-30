-- Prove2me | Theorems.hex_90.hex_d8.Thm_GlobalTheory_CMModel_mulStable_intCast_add_sub
-- name    : GlobalTheory.CMModel.mulStable_intCast_add_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:55.394517+00:00
-- url     : https://prove2.me/theorems/90d8d28e-0042-5b7e-bae5-4cf5384844e9
-- title:
--   CMModel: mul Stable int Cast add sub
-- statement:
--   The CMModel construction uses the mul Stable int Cast add sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisStableTorsionFamilyKer.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisStableTorsionFamilyKer.lean#L13-L20

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqAddPrimeOddModThreeValuationOneStatement
import Definitions.hex_5a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableKerRepsAddSubStatement
import Definitions.hex_f8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisStableTorsionFamilyKer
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

theorem GlobalTheory.CMModel.mulStable_intCast_add_sub (L : PeriodPair) (s : ℂ) (a : ℤ) (h : MulStable L s) :
    MulStable L (a + s) ∧ MulStable L (a - s) := by sorry
