-- Prove2me | Theorems.hex_cd.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_birational_of_scaled_b6f680506a4b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_birational_of_scaled_b6f680506a4b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:17.577211+00:00
-- url     : https://prove2.me/theorems/cd3bc335-e8e3-55e9-96bb-491daa14fa6b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef birational of scaled b6f680506a4b: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef birational of scaled b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef birational of scaled b6f680506a4b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef birational of scaled b6f680506a4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L246-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L246-L265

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_birational_of_scaled_b6f680506a4b {κ : Type} [Fintype κ] {y : (Σ k, ι k) → Ω} (hy : Birational y)
    (x : κ → Ω) (e : (Σ k, ι k) → κ) (lam : K → Ω) (hlam : ∀ k, lam k ≠ 0)
    (hx : ∀ p, x (e p) = lam p.1 * y p) :
    Birational (fun p : Σ _ : Unit, κ => x p.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«birational_of_scaled» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_birational_of_scaled_b6f680506a4b
