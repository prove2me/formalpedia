-- Prove2me | Theorems.hex_69.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_coeffPoly_coeff_last_96b655456c6a
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_coeffPoly_coeff_last_96b655456c6a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:40.197257+00:00
-- url     : https://prove2.me/theorems/699b0000-6cbe-57e8-ad20-3e798202ccdf
-- title:
--   P2 M Ground Theory Heights  Heights Inter Chart Finiteness coeff Poly coeff last 96b655456c6a: P2 M Ground Theory Heights  Heights Inter Chart Finiteness coeff Poly coeff last 96b655456c6a
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Chart Finiteness coeff Poly coeff last 96b655456c6a construction uses the P2 M Ground Theory Heights  Heights Inter Chart Finiteness coeff Poly coeff last 96b655456c6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/AevalNeZeroOfNotMem.lean#L41-L51

import Mathlib
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_21.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AevalNeZeroOfNotMem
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
open GroundTheory.Heights₂.Heights.Inter.ChartFiniteness
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')}

theorem P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_coeffPoly_coeff_last_96b655456c6a {F : Type} [Field F] {m : ℕ} (a : Fin (m + 1) → F) :
    (coeffPoly a).coeff m = a (Fin.last m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ChartFiniteness».«coeffPoly_coeff_last» := P2M_GroundTheory_Heights__Heights_Inter_ChartFiniteness_coeffPoly_coeff_last_96b655456c6a
