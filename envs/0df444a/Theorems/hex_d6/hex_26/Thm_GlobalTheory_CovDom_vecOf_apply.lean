-- Prove2me | Theorems.hex_d6.hex_26.Thm_GlobalTheory_CovDom_vecOf_apply
-- name    : GlobalTheory.CovDom.vecOf_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:36.6653+00:00
-- url     : https://prove2.me/theorems/d6262bb9-eab5-5558-95f1-5238cbf74d79
-- title:
--   Cov Dom: vec Of apply
-- statement:
--   The Cov Dom construction uses the vec Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConcreteGramHermitianNondegenerateLatticeSelfDua.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConcreteGramHermitianNondegenerateLatticeSelfDua.lean#L12-L16

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_ee.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConcreteGramHermitianNondegenerateLatticeSelfDua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovDom
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovDom.vecOf_apply (x : Fin (2 * D.R.rS + D.R.k + 1) → D.host.E) :
    vecOf X x = ∑ i, x i • X.bas (ci X i) := by sorry
