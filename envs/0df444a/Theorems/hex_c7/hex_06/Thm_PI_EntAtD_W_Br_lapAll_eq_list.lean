-- Prove2me | Theorems.hex_c7.hex_06.Thm_PI_EntAtD_W_Br_lapAll_eq_list
-- name    : PI.EntAtD.W.Br.lapAll_eq_list
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:22.095505+00:00
-- url     : https://prove2.me/theorems/c706b2b3-4512-55ff-bb99-8e1d697effdf
-- title:
--   Br: lap All eq list
-- statement:
--   The Br construction uses the lap All eq list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L399-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/Bridge.lean#L399-L403

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
variable [DecidableEq H]

theorem PI.EntAtD.W.Br.lapAll_eq_list (n : H → ℕ) :
    lapAll (H := H) N0 N1 n =
      (((Finset.univ : Finset H).toList.flatMap fun t => List.replicate (n t) t).map (lapT N0 N1)).prod := by sorry
