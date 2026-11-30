-- Prove2me | Theorems.hex_b2.hex_6b.Thm_ReciprocityTheory_ChartRestriction_L1_tor_lift
-- name    : ReciprocityTheory.ChartRestriction.L1.tor_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:08:46.078112+00:00
-- url     : https://prove2.me/theorems/b26badec-b696-5fb3-86fe-383cd23e4011
-- title:
--   L1: tor lift
-- statement:
--   The L1 construction uses the tor lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorLift.lean#L40-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorLift.lean#L40-L99

import Mathlib
import Definitions.hex_2d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorBasic
import Definitions.hex_50.hex_76.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorHensel
import Definitions.hex_24.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorSub
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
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
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}

theorem ReciprocityTheory.ChartRestriction.L1.tor_lift (h : GoodPair l g2 g3) (P : (shortW g2 g3).toAffine.Point) (hP0 : P ≠ 0)
    (hx : ‖px _ P‖ ≤ 1) (hy : ‖py _ P‖ = 1) :
    ∃ Q : (shortW g2 g3).toAffine.Point, InSub (MaximalUnramifiedExtension l) Q ∧ InFormalGroupPoints (P - Q) := by sorry
