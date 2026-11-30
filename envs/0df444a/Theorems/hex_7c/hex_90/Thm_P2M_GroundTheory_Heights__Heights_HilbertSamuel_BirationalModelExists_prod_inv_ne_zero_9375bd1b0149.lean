-- Prove2me | Theorems.hex_7c.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_prod_inv_ne_zero_9375bd1b0149
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_prod_inv_ne_zero_9375bd1b0149
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:16:42.468395+00:00
-- url     : https://prove2.me/theorems/7c90c623-9a78-5399-8c6a-b8fc2709f6b3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists prod inv ne zero 9375bd1b0149: P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists prod inv ne zero 93
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists prod inv ne zero 9375bd1b0149 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Birational Model Exists prod inv ne zero 9375bd1b0149 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBirationalModelExists.lean#L131-L133

import Mathlib
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_10.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogX
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BirationalModelExists
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (P : Ideal (MRing ι)) [P.IsPrime]
variable {P}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_prod_inv_ne_zero_9375bd1b0149 (c : ∀ k, ι k) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ P) (a : K → ℕ) :
    ∏ k, (coordClass P ⟨k, c k⟩)⁻¹ ^ a k ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BirationalModelExists».«prod_inv_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_prod_inv_ne_zero_9375bd1b0149
