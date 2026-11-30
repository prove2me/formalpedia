-- Prove2me | Theorems.hex_69.hex_00.Thm_GlobalTheory_WeilM_SiegelModel_hasDiagForm_of
-- name    : GlobalTheory.WeilM.SiegelModel.hasDiagForm_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:46:26.711921+00:00
-- url     : https://prove2.me/theorems/6900f860-eb71-5677-a7dd-08da95780b41
-- title:
--   Siegel Model: has Diag Form of
-- statement:
--   The Siegel Model construction uses the has Diag Form of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L524-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L524-L538

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
omit [Invertible (2 : R)]

theorem GlobalTheory.WeilM.SiegelModel.hasDiagForm_of (C : TestClass R) (S : Submodule ℂ ((κ → R) → ℂ)) (m : S →ₗ[ℂ] ℂ)
    (hS : ∀ φ ∈ C.sp (κ ⊕ κ), (fun u => φ (Sum.elim u u)) ∈ S)
    (hT : ∀ (f : S) (a : κ → R), ∃ h : (fun u => f.1 (u + a)) ∈ S, m ⟨_, h⟩ = m f)
    (h0 : ∃ φ, ∃ h : φ ∈ C.sp (κ ⊕ κ), m ⟨_, hS φ h⟩ ≠ 0)
    (hadm : ∀ l : ((κ ⊕ κ → R) → ℂ) →ₗ[ℂ] ℂ, (∀ φ (h : φ ∈ C.sp (κ ⊕ κ)), l φ = m ⟨_, hS φ h⟩) → l ∈ C.adm (κ ⊕ κ)) :
    HasDiagForm C κ := by sorry
