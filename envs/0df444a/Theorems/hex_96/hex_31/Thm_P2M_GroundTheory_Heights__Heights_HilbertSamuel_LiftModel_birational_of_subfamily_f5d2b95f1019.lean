-- Prove2me | Theorems.hex_96.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_birational_of_subfamily_f5d2b95f1019
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_birational_of_subfamily_f5d2b95f1019
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:32.865555+00:00
-- url     : https://prove2.me/theorems/9631d21a-117b-586b-81a8-f6f6e8076dbc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model birational of subfamily f5d2b95f1019: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model birational of subfamily f5d2b95f1019
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model birational of subfamily f5d2b95f1019 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model birational of subfamily f5d2b95f1019 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L121-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L121-L135

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_birational_of_subfamily_f5d2b95f1019 {Ω : Type} [Field Ω] {r : ℕ} (x₃ : Fin r → Ω) (F : Finset Ω)
    (h : ∀ j, x₃ j ∈ F) (hb : Birational (fun p : Σ _ : Unit, Fin r => x₃ p.2)) :
    Birational (fun p : Σ _ : Unit, F => (p.2 : Ω)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«birational_of_subfamily» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_birational_of_subfamily_f5d2b95f1019
