-- Prove2me | Theorems.hex_c9.hex_01.Thm_GlobalTheory_HWL_InvCont_frob_relation
-- name    : GlobalTheory.HWL.InvCont.frob_relation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:22:23.626593+00:00
-- url     : https://prove2.me/theorems/c901a3e6-7939-589f-b0d2-43a7425ae5c5
-- title:
--   Inv Cont: frob relation
-- statement:
--   The Inv Cont construction uses the frob relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L43-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasisConvergingOpenDisc.lean#L43-L87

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

theorem GlobalTheory.HWL.InvCont.frob_relation (γ φ : L⟦X⟧ →ₐ[L] L⟦X⟧) (G G' U U' V V' P P' : Matrix ι ι L⟦X⟧) (Q : L⟦X⟧) (m m' : ℕ)
    (hU : ∀ c : ι → L⟦X⟧, G.mulVec (fun i => γ (c i)) = c →
      c = U.mulVec fun i => C (constantCoeff (c i)))
    (hUV : U * V = 1) (hUV' : U' * V' = 1) (hGU' : G' * U'.map γ = U') (hQ : IsUnit Q)
    (hc : ∀ a, γ (φ a) = φ (γ a)) (hP : P * P' = Q ^ m' • (1 : Matrix ι ι L⟦X⟧))
    (hGP : γ Q ^ m • (P * G'.map φ) = Q ^ m • (G * P.map γ)) :
    ∃ A B : Matrix ι ι L, P * U'.map φ = Q ^ m • (U * A.map C) ∧
      Q ^ (m + m') • U = (Q ^ m' • P) * U'.map φ * B.map C ∧
      Q ^ (m + m') • V.transpose =
        (Q ^ (m + m) • P'.transpose) * V'.transpose.map φ * A.transpose.map C := by sorry
