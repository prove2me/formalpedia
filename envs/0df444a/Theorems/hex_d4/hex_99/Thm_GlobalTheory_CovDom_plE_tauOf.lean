-- Prove2me | Theorems.hex_d4.hex_99.Thm_GlobalTheory_CovDom_plE_tauOf
-- name    : GlobalTheory.CovDom.plE_tauOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:23:58.123944+00:00
-- url     : https://prove2.me/theorems/d499c4ec-97d4-5131-ae42-3875a3b41571
-- title:
--   Cov Dom: pl E tau Of
-- statement:
--   The Cov Dom construction uses the pl E tau Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePiPointsAtInfinitePlacesCMTypeImage.lean#L150-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePiPointsAtInfinitePlacesCMTypeImage.lean#L150-L151

import Mathlib
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadical
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImage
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
open GlobalTheory GlobalTheory.CovDom
variable (D : D7)

theorem GlobalTheory.CovDom.plE_tauOf (w : InfinitePlace D.host.E) : plE D (tauOf D w) = w := by sorry
