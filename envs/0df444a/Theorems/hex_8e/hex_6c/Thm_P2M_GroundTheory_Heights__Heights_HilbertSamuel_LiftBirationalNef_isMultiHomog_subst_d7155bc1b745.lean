-- Prove2me | Theorems.hex_8e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_isMultiHomog_subst_d7155bc1b745
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_isMultiHomog_subst_d7155bc1b745
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:23:12.64235+00:00
-- url     : https://prove2.me/theorems/8e6ca963-ed4e-5685-9231-e6034f73d0cc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef is Multi Homog subst d7155bc1b745: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef is Multi Homog subst d7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef is Multi Homog subst d7155bc1b745 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef is Multi Homog subst d7155bc1b745 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L218-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L218-L244

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalNef
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_isMultiHomog_subst_d7155bc1b745 {κ : Type} [Fintype κ] (e : (Σ k, ι k) → κ) {G : MRing ι} {d : K → ℕ}
    (hG : IsMultiHomog G d) :
    IsMultiHomog (aeval (fun p => (X (⟨(), e p⟩ : Σ _ : Unit, κ) : MRing (fun _ : Unit => κ))) G)
      (fun _ => ∑ k, d k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«isMultiHomog_subst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_isMultiHomog_subst_d7155bc1b745
