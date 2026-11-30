-- Prove2me | Theorems.hex_6b.hex_eb.Thm_GlobalTheory_PhiGam_QuotShift_qmult_add
-- name    : GlobalTheory.PhiGam.QuotShift.qmult_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:35.573801+00:00
-- url     : https://prove2.me/theorems/6beb2795-142f-500e-8f56-f619e631b515
-- title:
--   Quot Shift: qmult add
-- statement:
--   The Quot Shift construction uses the qmult add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientMultiplicityShiftLatticeQuotient.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientMultiplicityShiftLatticeQuotient.lean#L157-L161

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientMultiplicityShiftLatticeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.QuotShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]

theorem GlobalTheory.PhiGam.QuotShift.qmult_add (g : V →ₗ[k] V) (m : ℕ) {P Q S : Submodule k⟦X⟧ V} (hP : P.FG) (hS : S.FG) (h1 : S ≤ Q)
    (h2 : Q ≤ P) (cP : ∀ p ∈ P, nab g p ∈ P) (cQ : ∀ p ∈ Q, nab g p ∈ Q) (cS : ∀ p ∈ S, nab g p ∈ S)
    (h : sh (m : ℤ) P ≤ S) (x : k) : qmult g P S x = qmult g P Q x + qmult g Q S x := by sorry
