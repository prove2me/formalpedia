-- Prove2me | Theorems.hex_c2.hex_86.Thm_GlobalTheory_HWL_InvCont_invariant_of_comm
-- name    : GlobalTheory.HWL.InvCont.invariant_of_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:23.404562+00:00
-- url     : https://prove2.me/theorems/c2865f15-964c-5aef-a300-93bdcf3f1bd0
-- title:
--   Inv Cont: invariant of comm
-- statement:
--   The Inv Cont construction uses the invariant of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L31-L41

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {L : Type} [Field L] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.HWL.InvCont.invariant_of_comm (γ g : L⟦X⟧ →ₐ[L] L⟦X⟧) (G H U : Matrix ι ι L⟦X⟧)
    (hU : ∀ c : ι → L⟦X⟧, G.mulVec (fun i => γ (c i)) = c →
      c = U.mulVec fun i => C (constantCoeff (c i)))
    (hU0 : U.map constantCoeff = 1) (hGU : G * U.map γ = U) (hH0 : H.map constantCoeff = 1)
    (hg : ∀ a, constantCoeff (g a) = constantCoeff a) (hc : ∀ a, γ (g a) = g (γ a))
    (hGH : G * H.map γ = H * G.map g) : H * U.map g = U := by sorry
