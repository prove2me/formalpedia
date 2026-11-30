-- Prove2me | Theorems.hex_6f.hex_d7.Thm_LateralTheory_E_StandardEtaleChartsIdempotentGluing_goal_of
-- name    : LateralTheory.E.StandardEtaleChartsIdempotentGluing.goal_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:16:42.213371+00:00
-- url     : https://prove2.me/theorems/6fd7e98f-e075-5fca-8424-05ff3702d752
-- title:
--   Standard Etale Charts Idempotent Gluing: goal of
-- statement:
--   The Standard Etale Charts Idempotent Gluing construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StandardChartsLineZero.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StandardChartsLineZero.lean#L41-L57

import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Definitions.hex_89.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineZero
import Theorems.hex_90.hex_5c.Thm_LateralTheory_E_LZProperCut_goal_of
import Theorems.hex_44.hex_54.Thm_LateralTheory_E_LineZeroCut_goal_of
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.StandardEtaleChartsIdempotentGluing
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.StandardEtaleChartsIdempotentGluing.goal_of (hS : StdCharts) (hG : AlgGlue) : LateralTheory.E.t_E2Cut.LineZero := by sorry
