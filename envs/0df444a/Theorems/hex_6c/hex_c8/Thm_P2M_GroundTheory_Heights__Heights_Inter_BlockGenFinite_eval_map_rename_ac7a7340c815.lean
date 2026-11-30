-- Prove2me | Theorems.hex_6c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_map_rename_ac7a7340c815
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_map_rename_ac7a7340c815
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:53:31.42364+00:00
-- url     : https://prove2.me/theorems/6cc86cc5-1ff0-4ee3-9808-2daa0308a87f
-- title:
--   P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval map rename ac7a7340c815: P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval map rename ac7a7340c815
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval map rename ac7a7340c815 construction uses the P2 M Ground Theory Heights  Heights Inter Block Gen Finite eval map rename ac7a7340c815 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockGenFinite.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBlockGenFinite.lean#L36-L39

import Mathlib
import Definitions.hex_ed.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockRatioAlg
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_49.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockGenFinite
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
omit [Fintype K] [∀ k, Fintype (ι k)] [Fintype K'] [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_map_rename_ac7a7340c815 (v : (Σ k, ι k) → (Σ k', ι' k')) (s : MRing ι) (z' : (Σ k', ι' k') → ℂ) :
    eval z' (map (Int.castRingHom ℂ) (rename v s)) = eval (fun p ↦ z' (v p)) (map (Int.castRingHom ℂ) s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BlockGenFinite».«eval_map_rename» := P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_map_rename_ac7a7340c815
