-- Prove2me | Theorems.hex_b9.hex_d4.Thm_PositivityTheory_RgFd_square_integrable_of_norm
-- name    : PositivityTheory.RgFd.square_integrable_of_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:59:32.620477+00:00
-- url     : https://prove2.me/theorems/b9d48a8f-2f74-59b0-9287-4ae34c3dc0b2
-- title:
--   Rg Fd: square integrable of norm
-- statement:
--   The Rg Fd construction uses the square integrable of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/OperatorNormSigns/ExplicitFunctionSquareIntegrable.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/OperatorNormSigns/ExplicitFunctionSquareIntegrable.lean#L33-L57

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_9b.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_OperatorNormSigns_ExplicitFunctionSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem PositivityTheory.RgFd.square_integrable_of_norm : PsiNorm → PositivityTheory.RgDs.ExplicitFunctionSquareIntegrable := by sorry
