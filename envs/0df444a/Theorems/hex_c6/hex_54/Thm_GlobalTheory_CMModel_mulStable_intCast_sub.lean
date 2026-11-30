-- Prove2me | Theorems.hex_c6.hex_54.Thm_GlobalTheory_CMModel_mulStable_intCast_sub
-- name    : GlobalTheory.CMModel.mulStable_intCast_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:26:46.510548+00:00
-- url     : https://prove2.me/theorems/c654c62b-e45e-5f84-b5f8-cb5841789ae2
-- title:
--   CMModel: mul Stable int Cast sub
-- statement:
--   The CMModel construction uses the mul Stable int Cast sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableKerRepsAddSub.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableKerRepsAddSub.lean#L21-L28

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_61.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelEquivConjugatePointsStatement
import Definitions.hex_4e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableKerRepsAddSub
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

theorem GlobalTheory.CMModel.mulStable_intCast_sub {L : PeriodPair} {w : ℂ} (a : ℤ) (h : MulStable L w) :
    MulStable L ((a : ℂ) - w) := by sorry
