-- Prove2me | Theorems.hex_53.hex_1c.Thm_GlobalTheory_HWL_FixedBasis_surjective_of_matrix
-- name    : GlobalTheory.HWL.FixedBasis.surjective_of_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:26.389311+00:00
-- url     : https://prove2.me/theorems/531c6ae9-77d2-5ac8-90d5-22919c19972b
-- title:
--   Fixed Basis: surjective of matrix
-- statement:
--   The Fixed Basis construction uses the surjective of matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L160-L172

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

theorem GlobalTheory.HWL.FixedBasis.surjective_of_matrix {W : Type} [CommRing W] [DecidableEq ι] (j : W →+* R) (m : ι → M)
    (hm : Submodule.span R (Set.range m) = ⊤) (u : M →ₗ[R] M) (U : Matrix ι ι W)
    (hU : IsUnit U.det) (hu : ∀ k, u (m k) = ∑ i, j (U i k) • m i) : Function.Surjective u := by sorry
