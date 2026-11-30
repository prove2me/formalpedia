-- Prove2me | Theorems.hex_b9.hex_04.Thm_ReciprocityTheory_ChartRestriction_L1_desc_congr
-- name    : ReciprocityTheory.ChartRestriction.L1.desc_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:04:06.491384+00:00
-- url     : https://prove2.me/theorems/b9049866-3c4d-48b7-9629-e55ff331f84f
-- title:
--   L1: desc congr
-- statement:
--   The L1 construction uses the desc congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgHonC.lean#L44-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgHonC.lean#L44-L83

import Mathlib
import Definitions.hex_62.hex_95.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonA
import Definitions.hex_6e.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonB
import Definitions.hex_dd.hex_64.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonC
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
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {l : ℕ} {σ : K →+* K}

theorem ReciprocityTheory.ChartRestriction.L1.desc_congr (hl : l.Prime) (hl1 : ‖(l : K)‖ < 1) (D : PowerSeries K)
    (hD : DivBy (l : K) (derivative K D)) :
    DivBy (l : K) (D - (desc l D).subst ((X : PowerSeries K) ^ l)) ∧
      IntegralPS (derivative K (desc l D)) := by sorry
