-- Prove2me | Theorems.hex_57.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_proof_66015f12a39d
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_proof_66015f12a39d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:57.546381+00:00
-- url     : https://prove2.me/theorems/578c7aa8-1186-5041-8e92-1125ba06f883
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue proof 66015f12a39d: P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue proof 66015f12a39d
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue proof 66015f12a39d construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue proof 66015f12a39d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L54-L68

import Mathlib
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_1c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVecAtNeZero
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
import Theorems.hex_a8.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_proof_8dea7b49204d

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_proof_66015f12a39d (h : HermitianForm F E W) (v : Basis ι E W)
    (h1 : VecAtNeZero.Statement v) : LineEigenvalue.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineEigenvalue».«proof» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_proof_66015f12a39d
