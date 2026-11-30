-- Prove2me | Theorems.hex_74.hex_da.Thm_Formalism_MainNotions_S_Gauge_exists_injOn_expM
-- name    : Formalism.MainNotions.S.Gauge.exists_injOn_expM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:00:26.061761+00:00
-- url     : https://prove2.me/theorems/74da6e79-4c17-43b1-94f9-f701997ab704
-- title:
--   Gauge: exists inj On exp M
-- statement:
--   The Gauge construction uses the exists inj On exp M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L313-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SGauge.lean#L313-L328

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
open scoped Matrix.Norms.Operator

theorem Formalism.MainNotions.S.Gauge.exists_injOn_expM : ∃ δ > 0, ∀ X ∈ Metric.ball (0 : Matrix (Fin n) (Fin n) ℂ) δ,
    ∀ Y ∈ Metric.ball (0 : Matrix (Fin n) (Fin n) ℂ) δ, NormedSpace.exp X = NormedSpace.exp Y → X = Y := by sorry
