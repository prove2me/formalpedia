-- Prove2me | Theorems.hex_88.hex_62.Thm_GlobalTheory_AbFieldDim_exists_smoothOfRelativeDimension
-- name    : GlobalTheory.AbFieldDim.exists_smoothOfRelativeDimension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:58.07811+00:00
-- url     : https://prove2.me/theorems/886289ff-4272-5629-aa23-206eb57204b9
-- title:
--   Ab Field Dim: exists smooth Of Relative Dimension
-- statement:
--   The Ab Field Dim construction uses the exists smooth Of Relative Dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeSpecFieldSmoothOfRelativeDimension.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeSpecFieldSmoothOfRelativeDimension.lean#L11-L14

import Mathlib
import Definitions.hex_ce.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateHonda_73f9b4e24a0ca5bc
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_ea.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecFieldSmoothOfRelativeDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open scoped TensorProduct DirectSum
open ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.AbFieldDim

theorem GlobalTheory.AbFieldDim.exists_smoothOfRelativeDimension : ∀ (k : Type) [Field k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A],
    IsAbelianScheme A → ∃ g : ℕ, SmoothOfRelativeDimension g A.hom := by sorry
