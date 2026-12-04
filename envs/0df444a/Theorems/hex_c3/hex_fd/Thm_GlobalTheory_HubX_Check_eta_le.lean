-- Prove2me | Theorems.hex_c3.hex_fd.Thm_GlobalTheory_HubX_Check_eta_le
-- name    : GlobalTheory.HubX.Check.eta_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:24.988333+00:00
-- url     : https://prove2.me/theorems/c3fde542-7343-53b7-9eb4-0393a80413e4
-- title:
--   Check: eta le
-- statement:
--   The Check construction uses the eta le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L92-L95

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

theorem GlobalTheory.HubX.Check.eta_le (h : Canon L HW R X) : (X.eta : ℝ) ≤ 2 * L.etaSz ∧ L.etaSz ≤ (X.eta : ℝ) + 1 := by sorry
