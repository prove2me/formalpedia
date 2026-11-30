-- Prove2me | Theorems.hex_b0.hex_f0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_geR_of_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.geR_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:59.332036+00:00
-- url     : https://prove2.me/theorems/b0f0e430-46d4-5339-bd39-1a0a27ec8aee
-- title:
--   Pf: ge R of le
-- statement:
--   The Pf construction uses the ge R of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ColumnConditionsOfNumericBounds.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ColumnConditionsOfNumericBounds.lean#L111-L116

import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
import Definitions.hex_a7.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnConditionsOfNumericBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.geR_of_le {v : WithTop ℤ} {a : ℤ} {t : ℝ} (h : (a : WithTop ℤ) ≤ v) (ht : t ≤ (a : ℝ)) : geR v t := by sorry
