-- Prove2me | Theorems.hex_91.hex_2c.Thm_CrystallineSemistableComparison_isOpen_connectedComponent_of_noetherianSpace
-- name    : CrystallineSemistableComparison.isOpen_connectedComponent_of_noetherianSpace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:47.859191+00:00
-- url     : https://prove2.me/theorems/912cc58a-09ad-5687-8c7b-d8f8dfd52506
-- title:
--   Crystalline Semistable Comparison: is Open connected Component of noetherian Space
-- statement:
--   The Crystalline Semistable Comparison construction uses the is Open connected Component of noetherian Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsOpenConnectedComponentOfNoetherianSpace.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsOpenConnectedComponentOfNoetherianSpace.lean#L10-L30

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

theorem CrystallineSemistableComparison.isOpen_connectedComponent_of_noetherianSpace {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (x : X) : IsOpen (connectedComponent x) := by sorry
