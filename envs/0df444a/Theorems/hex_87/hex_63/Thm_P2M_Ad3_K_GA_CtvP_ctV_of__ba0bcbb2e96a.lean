-- Prove2me | Theorems.hex_87.hex_63.Thm_P2M_Ad3_K_GA_CtvP_ctV_of__ba0bcbb2e96a
-- name    : P2M_Ad3_K_GA_CtvP_ctV_of__ba0bcbb2e96a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:11.949417+00:00
-- url     : https://prove2.me/theorems/87636e36-e4a8-5789-9ab8-df7ed46f44bf
-- title:
--   P2 M Ad3 K GA Ctv P ct V of  ba0bcbb2e96a: P2 M Ad3 K GA Ctv P ct V of  ba0bcbb2e96a
-- statement:
--   The P2 M Ad3 K GA Ctv P ct V of  ba0bcbb2e96a construction uses the P2 M Ad3 K GA Ctv P ct V of  ba0bcbb2e96a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L162-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L162-L180

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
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
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]

theorem P2M_Ad3_K_GA_CtvP_ctV_of__ba0bcbb2e96a (h1 : MajV K) (h2 : ContW K) : CtV K := by sorry

alias «Ad3».«K».«GA».«CtvP».«ctV_of'» := P2M_Ad3_K_GA_CtvP_ctV_of__ba0bcbb2e96a
