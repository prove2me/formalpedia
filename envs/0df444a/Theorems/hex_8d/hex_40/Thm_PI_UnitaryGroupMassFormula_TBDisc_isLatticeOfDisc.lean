-- Prove2me | Theorems.hex_8d.hex_40.Thm_PI_UnitaryGroupMassFormula_TBDisc_isLatticeOfDisc
-- name    : PI.UnitaryGroupMassFormula.TBDisc.isLatticeOfDisc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:40:18.038186+00:00
-- url     : https://prove2.me/theorems/8d40b784-3ff3-4201-a9ba-f48d721c3318
-- title:
--   TBDisc: is Lattice Of Disc
-- statement:
--   The TBDisc construction uses the is Lattice Of Disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/DiscriminantEstimates/DiscriminantLemmas/UniformDiscreteness/FgOfUnifDiscrete.lean#L122-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/DiscriminantEstimates/DiscriminantLemmas/UniformDiscreteness/FgOfUnifDiscrete.lean#L122-L122

import Mathlib
import Definitions.hex_bf.hex_ba.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_RatIntUnifDiscrete
import Definitions.hex_25.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantLemmas_UniformDiscreteness_FgOfUnifDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.TBDisc
open NumberField ReciprocityTheory.ChartRestriction.G.TB

theorem PI.UnitaryGroupMassFormula.TBDisc.isLatticeOfDisc : IsLatticeOfDiscSt := by sorry
