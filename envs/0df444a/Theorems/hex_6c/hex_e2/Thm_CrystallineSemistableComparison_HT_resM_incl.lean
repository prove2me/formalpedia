-- Prove2me | Theorems.hex_6c.hex_e2.Thm_CrystallineSemistableComparison_HT_resM_incl
-- name    : CrystallineSemistableComparison.HT.resM_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:13:19.918588+00:00
-- url     : https://prove2.me/theorems/6ce229f2-931c-5078-b451-f589a671d8f0
-- title:
--   HT: res M incl
-- statement:
--   The HT construction uses the res M incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ResMIncl.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ResMIncl.lean#L32-L39

import Mathlib
import Definitions.hex_00.hex_a7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsDlogFirstChernClass
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
variable {Q}

theorem CrystallineSemistableComparison.HT.resM_incl {Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r r' : ℤ) (n : ℕ) (x : CH.H (sq (thFil L r) (thFil L r')) n) :
    (resM Q' r r').pull n x = ((incl h).sq (incl_fil h r) (incl_fil h r')).pull n ((resM Q r r').pull n x) := by sorry
