-- Prove2me | Theorems.hex_b7.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_smul_of_isMultiHomog_0744d4ac2018
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_smul_of_isMultiHomog_0744d4ac2018
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:40:28.756169+00:00
-- url     : https://prove2.me/theorems/b710d8ff-2951-5fb7-b289-4535db2eae7d
-- title:
--   P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval smul of is Multi Homog 0744d4ac2018: P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval smul of is Multi Homog 0744d4ac2018
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval smul of is Multi Homog 0744d4ac2018 construction uses the P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval smul of is Multi Homog 0744d4ac2018 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockGenFinite.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockGenFinite.lean#L18-L32

import Mathlib
import Definitions.hex_ed.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockRatioAlg
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_49.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockGenFinite
import Theorems.hex_10.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_of_isMultiHomog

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.BlockGenFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_smul_of_isMultiHomog_0744d4ac2018 {s : MRing ι} {a : K → ℕ} (hs : IsMultiHomog s a) (c : K → ℂ)
    (u : (Σ k, ι k) → ℂ) :
    eval (fun p ↦ c p.1 * u p) (map (Int.castRingHom ℂ) s) =
      (∏ k, c k ^ a k) * eval u (map (Int.castRingHom ℂ) s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BlockGenFinite».«eval_smul_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_smul_of_isMultiHomog_0744d4ac2018
