-- Prove2me | Theorems.hex_4a.hex_ad.Thm_Formalism_MainNotions_S_isCutoff_exists
-- name    : Formalism.MainNotions.S.isCutoff_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:33:58.153045+00:00
-- url     : https://prove2.me/theorems/4aad625a-5502-44e2-a3f5-6265264afbe5
-- title:
--   S: is Cutoff exists
-- statement:
--   The S construction uses the is Cutoff exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean#L548-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean#L548-L556

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_74.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DataS
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
attribute [instance] LocBessel.hsN LocBessel.hsI LocBessel.hsC LocBessel.wpN LocBessel.wpI LocBessel.wpF
  LocBessel.wqN LocBessel.wqI LocBessel.wqF

theorem Formalism.MainNotions.S.isCutoff_exists : ∃ χ : ℝ → ℝ, IsCutoff χ := by sorry
