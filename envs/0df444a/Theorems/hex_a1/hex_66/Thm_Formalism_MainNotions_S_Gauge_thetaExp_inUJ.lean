-- Prove2me | Theorems.hex_a1.hex_66.Thm_Formalism_MainNotions_S_Gauge_thetaExp_inUJ
-- name    : Formalism.MainNotions.S.Gauge.thetaExp_inUJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:13.696666+00:00
-- url     : https://prove2.me/theorems/a166e12b-144f-44e2-85c6-3bada1fbadb5
-- title:
--   Gauge: theta Exp in UJ
-- statement:
--   The Gauge construction uses the theta Exp in UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L347-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L347-L354

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.thetaExp_inUJ (ε : Fin n → Bool) (t : EuclideanSpace ℝ (Fin (dimL ε))) :
    Formalism.REAL.inUJ ε (Matrix.of (thetaExp ε t)) := by sorry
