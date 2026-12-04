-- Prove2me | Theorems.hex_c0.hex_bc.Thm_GlobalTheory_CovDom_RealPts_cjw_injective
-- name    : GlobalTheory.CovDom.RealPts.cjw_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:23:20.596561+00:00
-- url     : https://prove2.me/theorems/c0bc5406-174f-5196-98e2-1a2dfb4b6743
-- title:
--   Real Pts: cjw injective
-- statement:
--   The Real Pts construction uses the cjw injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportRealPointsBijectiveMultiplicative.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportRealPointsBijectiveMultiplicative.lean#L51-L53

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRealPointsBijectiveMultiplicative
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
noncomputable section
open GlobalTheory GlobalTheory.CovDom GlobalTheory.CovDom.RealPts

theorem GlobalTheory.CovDom.RealPts.cjw_injective (D : D7) (w : InfinitePlace D.host.E) : Function.Injective (cjw D w) := by sorry
