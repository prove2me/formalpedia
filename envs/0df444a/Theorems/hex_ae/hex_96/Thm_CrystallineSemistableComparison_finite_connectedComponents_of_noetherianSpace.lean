-- Prove2me | Theorems.hex_ae.hex_96.Thm_CrystallineSemistableComparison_finite_connectedComponents_of_noetherianSpace
-- name    : CrystallineSemistableComparison.finite_connectedComponents_of_noetherianSpace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:38.03815+00:00
-- url     : https://prove2.me/theorems/ae965231-6994-5c6f-8823-afd50ab34ce8
-- title:
--   Crystalline Semistable Comparison: finite connected Components of noetherian Space
-- statement:
--   The Crystalline Semistable Comparison construction uses the finite connected Components of noetherian Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsOpenConnectedComponentOfNoetherianSpace.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsOpenConnectedComponentOfNoetherianSpace.lean#L32-L41

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_1f.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponentOfNoetherianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.finite_connectedComponents_of_noetherianSpace (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (_root_.ConnectedComponents X) := by sorry
