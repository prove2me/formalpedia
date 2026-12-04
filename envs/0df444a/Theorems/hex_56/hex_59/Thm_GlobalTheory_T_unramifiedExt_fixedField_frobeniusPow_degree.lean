-- Prove2me | Theorems.hex_56.hex_59.Thm_GlobalTheory_T_unramifiedExt_fixedField_frobeniusPow_degree
-- name    : GlobalTheory.T.unramifiedExt_fixedField_frobeniusPow_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:49:40.09738+00:00
-- url     : https://prove2.me/theorems/56598fef-9f28-554d-aa0c-f30697c0edc4
-- title:
--   T: unramified Ext fixed Field frobenius Pow degree
-- statement:
--   The T construction uses the unramified Ext fixed Field frobenius Pow degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedExtFixedFieldFrobeniusPowDegreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedExtFixedFieldFrobeniusPowDegreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedExtFixedFieldFrobeniusPowDegree
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_dd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedExtFixedFieldFrobeniusPowDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramifiedExt_fixedField_frobeniusPow_degree : ∀ (l : ℕ) [Fact l.Prime] (r : ℕ), 0 < r → ∃ (E : FinExt l) (ω : Fin r → ↥(MaximalUnramifiedExtension l)), E.1 ≤ MaximalUnramifiedExtension l ∧ Module.finrank ℚ_[l] ↥E.1 = r ∧ (∀ c : ↥(MaximalUnramifiedExtension l), fr l r c = c ↔ (c : Om l) ∈ E.1) ∧ (∀ k, fr l r (ω k) = ω k) ∧ LinearIndependent ℚ_[l] ω ∧ (∀ c : ↥(MaximalUnramifiedExtension l), fr l r c = c → ∃ a : Fin r → ℚ_[l], c = ∑ k, a k • ω k) ∧ (Matrix.of fun m k : Fin r => fr l m (ω k)).det ≠ 0 := by sorry
