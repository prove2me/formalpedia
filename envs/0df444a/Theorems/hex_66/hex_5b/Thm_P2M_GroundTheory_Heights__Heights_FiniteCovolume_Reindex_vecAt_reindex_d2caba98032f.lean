-- Prove2me | Theorems.hex_66.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_vecAt_reindex_d2caba98032f
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_vecAt_reindex_d2caba98032f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:49:22.271802+00:00
-- url     : https://prove2.me/theorems/665bf8c0-0a92-54a7-86c4-bc97173104b5
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex vec At reindex d2caba98032f: P2 M Ground Theory Heights  Heights Finite Covolume Reindex vec At reindex d2caba98032f
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex vec At reindex d2caba98032f construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex vec At reindex d2caba98032f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L51-L54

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
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_vecAt_reindex_d2caba98032f (v : Basis ι E W) (e : ι ≃ κ) (x : W) :
    vecAt (v.reindex e) x = fun w => vecAt v x w ∘ e.symm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«vecAt_reindex» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_vecAt_reindex_d2caba98032f
