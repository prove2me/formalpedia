-- Prove2me | Theorems.hex_63.hex_38.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_reGL_symm_reGL_13341a196fc5
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_reGL_symm_reGL_13341a196fc5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:49:27.519124+00:00
-- url     : https://prove2.me/theorems/6338b390-2cea-4608-8a78-c82efeb4c658
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex re GL symm re GL 13341a196fc5: P2 M Ground Theory Heights  Heights Finite Covolume Reindex re GL symm re GL 13341a196fc5
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex re GL symm re GL 13341a196fc5 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex re GL symm re GL 13341a196fc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L22-L24

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_reGL_symm_reGL_13341a196fc5 (e : ι ≃ κ) (g : GL ι ℂ) : reGL e.symm (reGL e g) = g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«reGL_symm_reGL» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_reGL_symm_reGL_13341a196fc5
