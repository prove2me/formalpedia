-- Prove2me | Theorems.hex_54.hex_fd.Thm_GlobalTheory_HubX_Check_not_inert
-- name    : GlobalTheory.HubX.Check.not_inert
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:33:04.988484+00:00
-- url     : https://prove2.me/theorems/54fd4613-9e86-542a-88a7-8dc571ff7d39
-- title:
--   Check: not inert
-- statement:
--   The Check construction uses the not inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L97-L102

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}

theorem GlobalTheory.HubX.Check.not_inert {l : ℕ} (h1 : TwistedPlaces.SplitK D l) : ¬ TwistedPlaces.InertK D l := by sorry
