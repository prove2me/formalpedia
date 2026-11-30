-- Prove2me | Theorems.hex_aa.hex_77.Thm_ReciprocityTheory_MultiplicativeHeights_measurePreserving_tmUpd
-- name    : ReciprocityTheory.MultiplicativeHeights.measurePreserving_tmUpd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:02:32.5938+00:00
-- url     : https://prove2.me/theorems/aa770980-cbdf-464d-a9b5-cc03d2ff77b2
-- title:
--   Multiplicative Heights: measure Preserving tm Upd
-- statement:
--   The Multiplicative Heights construction uses the measure Preserving tm Upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusMeanB.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusMeanB.lean#L43-L57

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_06.hex_a7.Def_ReciprocityTheory_SemistableReduction_TorusMeanA
import Definitions.hex_9a.hex_64.Def_ReciprocityTheory_SemistableReduction_TorusMeanB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ReciprocityTheory.MultiplicativeHeights.measurePreserving_tmUpd (i : ι) :
    MeasurePreserving (tmUpd i) ((torusProb ι).prod unitIntervalMeasure) (torusProb ι) := by sorry
