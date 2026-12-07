-- Prove2me | Theorems.hex_a7.hex_c6.Thm_GlobalTheory_FinSchrIrred_mul_mem_of_sep
-- name    : GlobalTheory.FinSchrIrred.mul_mem_of_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:05.342007+00:00
-- url     : https://prove2.me/theorems/a7c6381a-10e7-5dea-ab82-c6b69004a1ef
-- title:
--   Fin Schr Irred: mul mem of sep
-- statement:
--   The Fin Schr Irred construction uses the mul mem of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergFiniteAdelicIrreducible.lean#L74-L84

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducible
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.FinSchrIrred
variable {X : Type} [TopologicalSpace X]
variable (A : Subalgebra ℂ (X → ℂ)) (hA : ∀ f ∈ A, IsLocallyConstant f)
  (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
include hA hsep
omit hA hsep

theorem GlobalTheory.FinSchrIrred.mul_mem_of_sep (N : Submodule ℂ (X → ℂ)) (hN : N ≤ SB X)
    (hs : ∀ x y : X, x ≠ y → ∃ f ∈ mult N, f x ≠ f y) {φ : X → ℂ} (hφ : IsLocallyConstant φ) {g : X → ℂ}
    (hg : g ∈ N) : φ * g ∈ N := by sorry
