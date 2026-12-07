-- Prove2me | Theorems.hex_80.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_im_ne_zero_c1cb2fd5ebbf
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_im_ne_zero_c1cb2fd5ebbf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:37.697698+00:00
-- url     : https://prove2.me/theorems/80a5da98-cca6-5c38-b127-aa9f3af4529a
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg exists im ne zero c1cb2fd5ebbf: P2 M Ground Theory Heights  Heights Chowla Selberg exists im ne zero c1cb2fd5ebbf
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg exists im ne zero c1cb2fd5ebbf construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg exists im ne zero c1cb2fd5ebbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L24-L44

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_im_ne_zero_c1cb2fd5ebbf [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
    (σ : K →+* ℂ) : ∃ x : K, (σ x).im ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«exists_im_ne_zero» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_im_ne_zero_c1cb2fd5ebbf
