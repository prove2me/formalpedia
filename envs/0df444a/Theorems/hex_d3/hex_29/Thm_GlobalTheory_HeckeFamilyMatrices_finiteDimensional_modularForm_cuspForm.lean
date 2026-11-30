-- Prove2me | Theorems.hex_d3.hex_29.Thm_GlobalTheory_HeckeFamilyMatrices_finiteDimensional_modularForm_cuspForm
-- name    : GlobalTheory.HeckeFamilyMatrices.finiteDimensional_modularForm_cuspForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:30.12281+00:00
-- url     : https://prove2.me/theorems/d329b167-8b50-470f-8bd9-c13dd3240d9e
-- title:
--   Hecke Family Matrices: finite Dimensional modular Form cusp Form
-- statement:
--   The Hecke Family Matrices construction uses the finite Dimensional modular Form cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean#L148-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean#L148-L155

import Mathlib
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
import Definitions.hex_2a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalModularFormCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory.HeckeFamilyMatrices.FinDim

theorem GlobalTheory.HeckeFamilyMatrices.finiteDimensional_modularForm_cuspForm :
    ∀ (Γ : Subgroup SL(2, ℤ)) (k : ℤ), Γ.FiniteIndex →
      FiniteDimensional ℂ (ModularForm Γ k) ∧ FiniteDimensional ℂ (CuspForm Γ k) := by sorry
