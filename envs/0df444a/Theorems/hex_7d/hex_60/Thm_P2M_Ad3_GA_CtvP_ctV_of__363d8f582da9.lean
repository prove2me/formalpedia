-- Prove2me | Theorems.hex_7d.hex_60.Thm_P2M_Ad3_GA_CtvP_ctV_of__363d8f582da9
-- name    : P2M_Ad3_GA_CtvP_ctV_of__363d8f582da9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:47.658263+00:00
-- url     : https://prove2.me/theorems/7d6064ec-c380-5ff1-b1e6-c5f52a5a6c7b
-- title:
--   P2 M Ad3 GA Ctv P ct V of  363d8f582da9: P2 M Ad3 GA Ctv P ct V of  363d8f582da9
-- statement:
--   The P2 M Ad3 GA Ctv P ct V of  363d8f582da9 construction uses the P2 M Ad3 GA Ctv P ct V of  363d8f582da9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L160-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L160-L178

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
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
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]

theorem P2M_Ad3_GA_CtvP_ctV_of__363d8f582da9 (h1 : MajV) (h2 : ContW) : CtV := by sorry

alias «Ad3».«GA».«CtvP».«ctV_of'» := P2M_Ad3_GA_CtvP_ctV_of__363d8f582da9
