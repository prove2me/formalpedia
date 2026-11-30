-- Prove2me | Theorems.hex_8c.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualIndexFinite_proof_70422a17ab2f
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualIndexFinite_proof_70422a17ab2f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:21.198411+00:00
-- url     : https://prove2.me/theorems/8c1484ea-3771-51be-9d34-b369680d9c91
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Dual Index Finite proof 70422a17ab2f: P2 M Ground Theory Heights  Heights Finite Covolume Dual Index Finite proof 70422a17ab2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Dual Index Finite proof 70422a17ab2f construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Dual Index Finite proof 70422a17ab2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PDualIndexFinite.lean#L15-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PDualIndexFinite.lean#L15-L72

import Mathlib
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualIndexFinite_proof_70422a17ab2f (h : HermitianForm F E W) : DualIndexFinite.Statement h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«DualIndexFinite».«proof» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualIndexFinite_proof_70422a17ab2f
