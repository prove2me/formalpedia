-- Prove2me | Theorems.hex_cf.hex_cc.Thm_GlobalTheory_TorRef_StepCheck_refines_zero
-- name    : GlobalTheory.TorRef.StepCheck.refines_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:42.562512+00:00
-- url     : https://prove2.me/theorems/cfcc0150-623a-5057-a199-2ff0bc4837c5
-- title:
--   Step Check: refines zero
-- statement:
--   The Step Check construction uses the refines zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L147-L151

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)

theorem GlobalTheory.TorRef.StepCheck.refines_zero (φs : InvFun ℤ) (𝒩 : Finset ℕ) : Refines H 0 φs 𝒩 (posMin (𝓞 E)) := by sorry
