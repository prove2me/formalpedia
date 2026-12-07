-- Prove2me | Theorems.hex_7a.hex_aa.Thm_Ad3_GP_mult_wR
-- name    : Ad3.GP.mult_wR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:50.053476+00:00
-- url     : https://prove2.me/theorems/7aaa7171-737e-53a9-8a17-129dd6098de9
-- title:
--   GP: mult w R
-- statement:
--   The GP construction uses the mult w R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/EulReal.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/EulReal.lean#L44-L45

import Definitions.hex_25.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulDefs
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_49.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3 Ad3.GP
attribute [local instance] uniqueInfinitePlaceRat

theorem Ad3.GP.mult_wR : wR.mult = 1 := by sorry
