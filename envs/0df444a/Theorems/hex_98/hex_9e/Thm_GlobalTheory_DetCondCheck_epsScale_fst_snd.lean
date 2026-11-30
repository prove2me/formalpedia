-- Prove2me | Theorems.hex_98.hex_9e.Thm_GlobalTheory_DetCondCheck_epsScale_fst_snd
-- name    : GlobalTheory.DetCondCheck.epsScale_fst_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:02.181602+00:00
-- url     : https://prove2.me/theorems/989e76fe-76bb-5cdf-b0a8-662b88adebcb
-- title:
--   Det Cond Check: eps Scale fst snd
-- statement:
--   The Det Cond Check construction uses the eps Scale fst snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/DetCondOfNotIsSquare.lean#L13-L15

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

theorem GlobalTheory.DetCondCheck.epsScale_fst_snd {k : Type} [Field k] (c : k) (x : DualNumber k) :
    (epsScale c x).fst = x.fst ∧ (epsScale c x).snd = c * x.snd := by sorry
