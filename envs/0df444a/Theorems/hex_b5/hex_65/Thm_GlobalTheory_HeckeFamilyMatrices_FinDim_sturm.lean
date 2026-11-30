-- Prove2me | Theorems.hex_b5.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_sturm
-- name    : GlobalTheory.HeckeFamilyMatrices.FinDim.sturm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:16.563269+00:00
-- url     : https://prove2.me/theorems/b565a0ec-3edb-524a-ba54-d8f2303922bf
-- title:
--   Fin Dim: sturm
-- statement:
--   The Fin Dim construction uses the sturm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean#L108-L121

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

theorem GlobalTheory.HeckeFamilyMatrices.FinDim.sturm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (k : ℤ) :
    ∃ m : ℕ, ∀ f : ModularForm Γ k, (∀ n < m, (qExpansion h f).coeff n = 0) → f = 0 := by sorry
