-- Prove2me | Theorems.hex_7b.hex_d4.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_per_eq
-- name    : GlobalTheory.HeckeFamilyMatrices.PerCoc.per_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:25:40.281875+00:00
-- url     : https://prove2.me/theorems/7bd4402a-a899-5ef3-832d-64f617116590
-- title:
--   Per Coc: per eq
-- statement:
--   The Per Coc construction uses the per eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerPeriodCocycleMemCocyclesAndEq.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerPeriodCocycleMemCocyclesAndEq.lean#L87-L93

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.PerCoc

theorem GlobalTheory.HeckeFamilyMatrices.PerCoc.per_eq (Γ : Subgroup SL(2, ℤ)) (k : ℕ) (hk : 2 ≤ k) (f : ModularForm Γ (k : ℤ)) (γ : Γ) (τ : ℍ) :
    per Γ (k - 2) ⇑f γ =
      slP (k - 2) (mat γ) (eichler (k - 2) ⇑f ((γ : SL(2, ℤ)) • τ)) - eichler (k - 2) ⇑f τ := by sorry
