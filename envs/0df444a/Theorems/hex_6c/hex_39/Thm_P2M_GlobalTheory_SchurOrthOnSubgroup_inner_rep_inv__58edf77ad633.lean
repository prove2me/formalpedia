-- Prove2me | Theorems.hex_6c.hex_39.Thm_P2M_GlobalTheory_SchurOrthOnSubgroup_inner_rep_inv__58edf77ad633
-- name    : P2M_GlobalTheory_SchurOrthOnSubgroup_inner_rep_inv__58edf77ad633
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:30:27.355751+00:00
-- url     : https://prove2.me/theorems/6c39e277-5243-4a90-8ad2-675f36fcb66e
-- title:
--   P2 M Global Theory Schur Orth On Subgroup inner rep inv  58edf77ad633: P2 M Global Theory Schur Orth On Subgroup inner rep inv  58edf77ad633
-- statement:
--   The P2 M Global Theory Schur Orth On Subgroup inner rep inv  58edf77ad633 construction uses the P2 M Global Theory Schur Orth On Subgroup inner rep inv  58edf77ad633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalitySubgroupMeasureOne.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalitySubgroupMeasureOne.lean#L31-L33

import Mathlib
import Definitions.hex_c5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalitySubgroupMeasureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SchurOrthOnSubgroup
variable {G : Type} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem P2M_GlobalTheory_SchurOrthOnSubgroup_inner_rep_inv__58edf77ad633 (ρ : G →* Module.End ℂ W) (hU : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G) (x y : W) : ⟪x, ρ g⁻¹ y⟫_ℂ = ⟪ρ g x, y⟫_ℂ := by sorry

alias «GlobalTheory».«SchurOrthOnSubgroup».«inner_rep_inv'» := P2M_GlobalTheory_SchurOrthOnSubgroup_inner_rep_inv__58edf77ad633
