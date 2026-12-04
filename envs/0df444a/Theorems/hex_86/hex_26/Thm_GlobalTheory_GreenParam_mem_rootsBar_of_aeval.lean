-- Prove2me | Theorems.hex_86.hex_26.Thm_GlobalTheory_GreenParam_mem_rootsBar_of_aeval
-- name    : GlobalTheory.GreenParam.mem_rootsBar_of_aeval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:43:52.079319+00:00
-- url     : https://prove2.me/theorems/8626e403-45b9-5e24-8c8b-c76329712c3d
-- title:
--   Green Param: mem roots Bar of aeval
-- statement:
--   The Green Param construction uses the mem roots Bar of aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspParamOfGreenParametrisation.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspParamOfGreenParametrisation.lean#L28-L32

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspidalLabelPolynomialUniqueAllPrimes
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_a9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspParamOfGreenParametrisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Polynomial Formalism.L2.NT
open GlobalTheory GlobalTheory.GreenParam
open GlobalTheory.GLq GlobalTheory.GLq.LabelUnique Formalism.IrreducibleCountingLemmas.TYPES
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GreenParam.mem_rootsBar_of_aeval {P : (ZMod g)[X]} (hP : P ≠ 0) {x : Formalism.CyclotomicNorms.Fbar g}
    (hx : aeval x P = 0) : x ∈ Formalism.CyclotomicNorms.rootsBar P := by sorry
