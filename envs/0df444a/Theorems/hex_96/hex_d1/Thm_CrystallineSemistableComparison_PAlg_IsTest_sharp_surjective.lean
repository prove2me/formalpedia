-- Prove2me | Theorems.hex_96.hex_d1.Thm_CrystallineSemistableComparison_PAlg_IsTest_sharp_surjective
-- name    : CrystallineSemistableComparison.PAlg.IsTest.sharp_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:45:59.640722+00:00
-- url     : https://prove2.me/theorems/96d11a15-5636-592e-b350-1e3191a7e73d
-- title:
--   Is Test: sharp surjective
-- statement:
--   The Is Test construction uses the sharp surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L86-L96

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}

theorem CrystallineSemistableComparison.PAlg.IsTest.sharp_surjective (h : A.IsTest) : Function.Surjective A.sharp := by sorry
