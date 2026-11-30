-- Prove2me | Theorems.hex_d3.hex_8d.Thm_GlobalTheory_DetCondCheck_map_rt_eq_neg
-- name    : GlobalTheory.DetCondCheck.map_rt_eq_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:07.631879+00:00
-- url     : https://prove2.me/theorems/d38db227-6a8c-57ef-8b6b-15d14637b027
-- title:
--   Det Cond Check: map rt eq neg
-- statement:
--   The Det Cond Check construction uses the map rt eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L26-L29

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.DetCondCheck.map_rt_eq_neg (H : Host E) {k : Type} [Field k] {ρ : k} (hρ : ρ ^ 2 = -(H.d : k))
    (τ : 𝓞 E →+* k) (h : τ H.rt ≠ ρ) : τ H.rt = -ρ := by sorry
