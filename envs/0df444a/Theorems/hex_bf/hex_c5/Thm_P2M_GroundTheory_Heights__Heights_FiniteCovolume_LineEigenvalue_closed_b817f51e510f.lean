-- Prove2me | Theorems.hex_bf.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_closed_b817f51e510f
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_closed_b817f51e510f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:21:34.708827+00:00
-- url     : https://prove2.me/theorems/bfc5532f-8ca1-458a-8ef3-f5e9bfa11269
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue closed b817f51e510f: P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue closed b817f51e510f
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue closed b817f51e510f construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue closed b817f51e510f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L70-L72

import Mathlib
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_1c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVecAtNeZero
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [NumberField E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_closed_b817f51e510f (h : HermitianForm F E W) (v : Basis ι E W) :
    LineEigenvalue.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineEigenvalue».«closed» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_closed_b817f51e510f
