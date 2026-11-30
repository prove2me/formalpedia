-- Prove2me | Theorems.hex_5b.hex_c0.Thm_GlobalTheory_CellDens_Deriv_diag_deriv
-- name    : GlobalTheory.CellDens.Deriv.diag_deriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:41:18.496234+00:00
-- url     : https://prove2.me/theorems/5bc0be88-743e-50a5-8fd2-81b3f6d11396
-- title:
--   Deriv: diag deriv
-- statement:
--   The Deriv construction uses the diag deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L123-L135

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.CellDens.Deriv.diag_deriv (k r : ℕ) :
    ∃ D : (Fin r → ℂ) →L[ℝ] Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
      HasStrictFDerivAt (fun x : Fin r → ℂ => Matrix.diagonal (dg k r (fun a => 1 + x a))) D 0 ∧
      ∀ x, D x = torD k r x := by sorry
