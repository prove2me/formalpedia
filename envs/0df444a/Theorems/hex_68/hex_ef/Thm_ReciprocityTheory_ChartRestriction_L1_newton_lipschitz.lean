-- Prove2me | Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_L1_newton_lipschitz
-- name    : ReciprocityTheory.ChartRestriction.L1.newton_lipschitz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:36:11.347322+00:00
-- url     : https://prove2.me/theorems/68ef7d75-3df9-45f8-b6cd-eee4a4fbf1ee
-- title:
--   L1: newton lipschitz
-- statement:
--   The L1 construction uses the newton lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/KurNewton.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/KurNewton.lean#L59-L68

import Mathlib
import Definitions.hex_8b.hex_6f.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KurDefs
import Definitions.hex_e1.hex_ac.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KurNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem ReciprocityTheory.ChartRestriction.L1.newton_lipschitz (P : Polynomial K) (hP : ∀ i, ‖P.coeff i‖ ≤ 1) (x y : K)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖P.eval x - P.eval y‖ ≤ ‖x - y‖ := by sorry
