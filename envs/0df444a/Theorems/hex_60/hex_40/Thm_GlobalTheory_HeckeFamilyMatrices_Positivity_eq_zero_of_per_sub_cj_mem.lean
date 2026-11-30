-- Prove2me | Theorems.hex_60.hex_40.Thm_GlobalTheory_HeckeFamilyMatrices_Positivity_eq_zero_of_per_sub_cj_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.Positivity.eq_zero_of_per_sub_cj_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:56:54.22756+00:00
-- url     : https://prove2.me/theorems/6040c548-302e-4e00-9fee-8af1420ae9a5
-- title:
--   Positivity: eq zero of per sub cj mem
-- statement:
--   The Positivity construction uses the eq zero of per sub cj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormsEqZeroOfPeriodSubConjCoboundary.lean#L188-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormsEqZeroOfPeriodSubConjCoboundary.lean#L188-L244

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecayAtCusp
import Definitions.hex_7e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormEqZeroOfPeriodicOfBound
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
import Definitions.hex_e8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormsEqZeroOfPeriodSubConjCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Positivity
open Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold

theorem GlobalTheory.HeckeFamilyMatrices.Positivity.eq_zero_of_per_sub_cj_mem : ∀ (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℕ), 5 ≤ N →
    Γ ≤ CongruenceSubgroup.Gamma1 N → Γ.FiniteIndex → 3 ≤ k → ∀ (f h : CuspForm Γ (k : ℤ)),
    _root_.GlobalTheory.HeckeFamilyMatrices.per Γ (k - 2) ⇑f - _root_.GlobalTheory.HeckeFamilyMatrices.cj (_root_.GlobalTheory.HeckeFamilyMatrices.per Γ (k - 2) ⇑h) ∈
      _root_.GlobalTheory.HeckeFamilyMatrices.B1 Γ (k - 2) → f = 0 ∧ h = 0 := by sorry
