-- Prove2me | Theorems.hex_4f.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mConeMapOver_map_4ed3bc6b6b02
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mConeMapOver_map_4ed3bc6b6b02
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:23:18.58826+00:00
-- url     : https://prove2.me/theorems/4ff25142-8eed-51db-a4d5-d50c9a3b6126
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef m Cone Map Over map 4ed3bc6b6b02: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef m Cone Map Over map 4ed3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef m Cone Map Over map 4ed3bc6b6b02 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Nef m Cone Map Over map 4ed3bc6b6b02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalNef.lean#L34-L37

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mConeMapOver_map_4ed3bc6b6b02 (y : (Σ k, ι k) → Ω) (F : MRing ι) :
    KH.mConeMapOver ℚ y (MvPolynomial.map (Int.castRingHom ℚ) F) = mConeMap y F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalNef».«mConeMapOver_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mConeMapOver_map_4ed3bc6b6b02
