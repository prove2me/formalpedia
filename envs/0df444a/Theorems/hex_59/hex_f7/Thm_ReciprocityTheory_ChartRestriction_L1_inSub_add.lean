-- Prove2me | Theorems.hex_59.hex_f7.Thm_ReciprocityTheory_ChartRestriction_L1_inSub_add
-- name    : ReciprocityTheory.ChartRestriction.L1.inSub_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T10:46:09.026511+00:00
-- url     : https://prove2.me/theorems/59f716e5-1cc6-5a3b-8a22-cf855ae6fa7d
-- title:
--   L1: in Sub add
-- statement:
--   The L1 construction uses the in Sub add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorSub.lean#L107-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorSub.lean#L107-L124

import Mathlib
import Definitions.hex_65.hex_64.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorDefs
import Definitions.hex_24.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorSub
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
variable {C : Type} [Field C] (K : Subfield C) (W : WeierstrassCurve C)

theorem ReciprocityTheory.ChartRestriction.L1.inSub_add (hW : CoeffSub K W) (P Q : W.toAffine.Point) (hP : InSub K P) (hQ : InSub K Q) :
    InSub K (P + Q) := by sorry
