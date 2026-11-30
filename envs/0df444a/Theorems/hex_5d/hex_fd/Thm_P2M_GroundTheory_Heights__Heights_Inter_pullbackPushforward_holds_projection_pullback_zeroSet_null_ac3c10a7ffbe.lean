-- Prove2me | Theorems.hex_5d.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_projection_pullback_zeroSet_null_ac3c10a7ffbe
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_projection_pullback_zeroSet_null_ac3c10a7ffbe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:40:51.234172+00:00
-- url     : https://prove2.me/theorems/5dfd9c3d-bd96-5372-ad60-c21d97c18653
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds projection pullback zero Set null ac3c10a7ffbe: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds projection pul
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds projection pullback zero Set null ac3c10a7ffbe construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds projection pullback zero Set null ac3c10a7ffbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ProjectionPullbackZeroSetNull.lean#L79-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ProjectionPullbackZeroSetNull.lean#L79-L173

import Mathlib
import Definitions.hex_94.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_HasStrictFDerivAtEquiv
import Definitions.hex_96.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockGenFinite
import Definitions.hex_1a.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjectionPullbackZeroSetNull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_projection_pullback_zeroSet_null_ac3c10a7ffbe (hGen : BlockGenFinite.Statement) (hv : IsBlockMap κ v)
    (hP' : IsArithVar P' (n + 1)) (hP : IsArithVar (imageZ v P') (n + 1))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (hΨ : IsGoodProj (imageZ v P') Ψ)
    (j : Fin R.A.n) :
    volume ((R.A.chart j).target ∩
      (R.A.chart j).symm ⁻¹' {x | Ψ (segre (pullPt R v x)) 0 = 0}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«projection_pullback_zeroSet_null» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_projection_pullback_zeroSet_null_ac3c10a7ffbe
