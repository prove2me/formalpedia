-- Prove2me | Theorems.hex_a1.hex_26.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_archReindex_archEmbed_fdb787d18b0b
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_archReindex_archEmbed_fdb787d18b0b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:01.901619+00:00
-- url     : https://prove2.me/theorems/a126ea0f-8c04-4167-a565-f6fa0b71a756
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Reindex arch Reindex arch Embed fdb787d18b0b: P2 M Ground Theory Heights  Heights Finite Covolume Reindex arch Reindex arch Embed fdb787d18b0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Reindex arch Reindex arch Embed fdb787d18b0b construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Reindex arch Reindex arch Embed fdb787d18b0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L136-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/ReindexBasis.lean#L136-L148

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
variable [NumberField E]
variable [NumberField F] [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_archReindex_archEmbed_fdb787d18b0b (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ)
    (γ : h.unitaryGroup) : archReindex h v e (archEmbed h v γ) = archEmbed h (v.reindex e) γ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«Reindex».«archReindex_archEmbed» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_archReindex_archEmbed_fdb787d18b0b
