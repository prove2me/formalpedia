-- Prove2me | Theorems.hex_76.hex_3b.Thm_GlobalTheory_WeylDualData_fockQ_sum_zsmul
-- name    : GlobalTheory.WeylDualData.fockQ_sum_zsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:44.304582+00:00
-- url     : https://prove2.me/theorems/763b1986-d31e-5497-a4c6-8306a99f9cdd
-- title:
--   Weyl Dual Data: fock Q sum zsmul
-- statement:
--   The Weyl Dual Data construction uses the fock Q sum zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnProductTransitionMatrices.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnProductTransitionMatrices.lean#L12-L18

import Mathlib
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_bb.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnProductTransitionMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylDualData
open Formalism.BasicNotions Formalism.L2.DIV

theorem GlobalTheory.WeylDualData.fockQ_sum_zsmul {σ κ : Type} [Fintype κ] (c : κ → ℤ) (f : κ → MvPolynomial σ ℚ)
    (g : MvPolynomial σ ℚ) :
    Formalism.GradedWeylDivisibility.fockQ (∑ i, c i • f i) g = ∑ i, (c i : ℚ) * Formalism.GradedWeylDivisibility.fockQ (f i) g := by sorry
