-- Prove2me | Theorems.hex_9f.hex_30.Thm_Ad3_SchwartzSpaceL2_punr
-- name    : Ad3.SchwartzSpaceL2.punr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:24.654472+00:00
-- url     : https://prove2.me/theorems/9f3072b7-731a-5ff1-9303-1b4dfd86c844
-- title:
--   Schwartz Space L2: punr
-- statement:
--   The Schwartz Space L2 construction uses the punr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SqrtHalf.lean#L39-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SqrtHalf.lean#L39-L71

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_35.hex_b9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SumIccTelescope
import Definitions.hex_2e.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_IndicatorIntegersEq
import Definitions.hex_83.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SqrtHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2

theorem Ad3.SchwartzSpaceL2.punr : SUnr := by sorry
