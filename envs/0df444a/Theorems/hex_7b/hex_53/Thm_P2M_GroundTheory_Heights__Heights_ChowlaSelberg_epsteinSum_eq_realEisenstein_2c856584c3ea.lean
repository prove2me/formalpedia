-- Prove2me | Theorems.hex_7b.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_epsteinSum_eq_realEisenstein_2c856584c3ea
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_epsteinSum_eq_realEisenstein_2c856584c3ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:18.417245+00:00
-- url     : https://prove2.me/theorems/7b53f8ac-0da8-570c-b010-67e8ce2b740b
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg epstein Sum eq real Eisenstein 2c856584c3ea: P2 M Ground Theory Heights  Heights Chowla Selberg epstein Sum eq real Eisenstein 2c856584c3ea
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg epstein Sum eq real Eisenstein 2c856584c3ea construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg epstein Sum eq real Eisenstein 2c856584c3ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L61-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L61-L129

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_4f.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassPeriodInvConj
import Definitions.hex_27.hex_71.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassReducedParamsNonemptyPf
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_epsteinSum_eq_realEisenstein_2c856584c3ea {Λ : Submodule ℤ ℂ} {τ : ℍ} {c : ℂ} (hc : c ≠ 0)
    (h : (fun z => c * z) '' (Λ : Set ℂ) = Theta.latticeOf (τ : ℂ)) (s : ℝ) :
    epsteinSum Λ s = Theta.realEisenstein τ s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«epsteinSum_eq_realEisenstein» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_epsteinSum_eq_realEisenstein_2c856584c3ea
