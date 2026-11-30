-- Prove2me | Theorems.hex_b1.hex_e8.Thm_ReciprocityTheory_ChartRestriction_L1_formalGroup_nsmul_estimate
-- name    : ReciprocityTheory.ChartRestriction.L1.formalGroup_nsmul_estimate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T21:49:57.221896+00:00
-- url     : https://prove2.me/theorems/b1e82045-a2be-4f9f-b692-3edd4f4b2ea1
-- title:
--   L1: formal Group nsmul estimate
-- statement:
--   The L1 construction uses the formal Group nsmul estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorContr.lean#L15-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorContr.lean#L15-L48

import Mathlib
import Definitions.hex_c2.hex_c9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorChord
import Definitions.hex_33.hex_f3.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorContr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]

theorem ReciprocityTheory.ChartRestriction.L1.formalGroup_nsmul_estimate (W : WeierstrassCurve C) (hW : IntegralModel W) (hΔ : ‖W.Δ‖ = 1)
    (D : W.toAffine.Point) (hD : InFormalGroupPoints D) (n : ℕ) :
    InFormalGroupPoints (n • D) ∧ ‖uOf (n • D) - (n : C) * uOf D‖ ≤ ‖uOf D‖ ^ 2 := by sorry
