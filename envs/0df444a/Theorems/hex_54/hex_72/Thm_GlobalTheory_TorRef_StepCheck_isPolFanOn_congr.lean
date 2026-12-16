-- Prove2me | Theorems.hex_54.hex_72.Thm_GlobalTheory_TorRef_StepCheck_isPolFanOn_congr
-- name    : GlobalTheory.TorRef.StepCheck.isPolFanOn_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:34.19586+00:00
-- url     : https://prove2.me/theorems/5472d0b6-f59a-59f1-b20b-21fb110bc798
-- title:
--   Step Check: is Pol Fan On congr
-- statement:
--   The Step Check construction uses the is Pol Fan On congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L94-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L94-L111

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {O : Type} [CommRing O]
variable {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
variable {bar : O → O} {φ φ' : InvFun O}

theorem GlobalTheory.TorRef.StepCheck.isPolFanOn_congr (h : ∀ B : X → X → ℝ, (∀ y, 0 ≤ B y y) → φ.eval X B = φ'.eval X B)
    (hφ : IsPolFanOn bar φ X) : IsPolFanOn bar φ' X := by sorry
