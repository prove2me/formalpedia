-- Prove2me | Theorems.hex_b0.hex_dc.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_finiteDimensional_of_isArithmetic
-- name    : GlobalTheory.HeckeFamilyMatrices.FinDim.finiteDimensional_of_isArithmetic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:13.578509+00:00
-- url     : https://prove2.me/theorems/b0dc3bb7-5a9e-4c1c-967e-cf5e30eba236
-- title:
--   Fin Dim: finite Dimensional of is Arithmetic
-- statement:
--   The Fin Dim construction uses the finite Dimensional of is Arithmetic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean#L135-L142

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.FinDim
open Asymptotics Filter Topology Function

theorem GlobalTheory.HeckeFamilyMatrices.FinDim.finiteDimensional_of_isArithmetic (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) :
    FiniteDimensional ℂ (ModularForm Γ k) := by sorry
