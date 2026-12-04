-- Prove2me | Theorems.hex_b6.hex_c6.Thm_CrystallineSemistableComparison_PAlg_algebraMap_Ug_injective
-- name    : CrystallineSemistableComparison.PAlg.algebraMap_Ug_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:39:42.733177+00:00
-- url     : https://prove2.me/theorems/b6c6837d-e7c0-5070-99e7-007a1d7b7750
-- title:
--   PAlg: algebra Map Ug injective
-- statement:
--   The PAlg construction uses the algebra Map Ug injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L75-L76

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

theorem CrystallineSemistableComparison.PAlg.algebraMap_Ug_injective (A : PAlg l) : Function.Injective (algebraMap A.U A.Ug) := by sorry
