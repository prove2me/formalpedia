-- Prove2me | Theorems.hex_ae.hex_00.Thm_P2M_Ad3_GA_CtvP_hGen_of__0560f066ee57
-- name    : P2M_Ad3_GA_CtvP_hGen_of__0560f066ee57
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:39.223193+00:00
-- url     : https://prove2.me/theorems/ae006167-3663-5dcf-a076-20d755d60005
-- title:
--   P2 M Ad3 GA Ctv P h Gen of  0560f066ee57: P2 M Ad3 GA Ctv P h Gen of  0560f066ee57
-- statement:
--   The P2 M Ad3 GA Ctv P h Gen of  0560f066ee57 construction uses the P2 M Ad3 GA Ctv P h Gen of  0560f066ee57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L468-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L468-L484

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

theorem P2M_Ad3_GA_CtvP_hGen_of__0560f066ee57 (h1 : MajU) (h1' : MajV) (h2 : ContW) : HGen := by sorry

alias «Ad3».«GA».«CtvP».«hGen_of'» := P2M_Ad3_GA_CtvP_hGen_of__0560f066ee57
