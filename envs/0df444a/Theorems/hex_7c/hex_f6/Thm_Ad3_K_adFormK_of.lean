-- Prove2me | Theorems.hex_7c.hex_f6.Thm_Ad3_K_adFormK_of
-- name    : Ad3.K.adFormK_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:22.640292+00:00
-- url     : https://prove2.me/theorems/7cf668e6-7508-5aa1-8f93-df61d21dac64
-- title:
--   K: ad Form K of
-- statement:
--   The K construction uses the ad Form K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/ComplexMatrix3.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/ComplexMatrix3.lean#L196-L201

import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_8c.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_ComplexMatrix3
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
open Ad3 Ad3.K
variable (K : Type) [Field K] [NumberField K]
variable {K}

theorem Ad3.K.adFormK_of (h1 : LocFG) (h2 : LocU) (h3 : LocC) (h4 : MellinK K) (h5 : GlobK K) (h6 : ConvAK K) (h7 : ThK K) :
    AdFormK K := by sorry
