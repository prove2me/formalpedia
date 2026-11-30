-- Prove2me | Theorems.hex_a4.hex_1d.Thm_GlobalTheory_Eis_Conv_CovSkew_exists_coords
-- name    : GlobalTheory.Eis.Conv.CovSkew.exists_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:36.405511+00:00
-- url     : https://prove2.me/theorems/a41da66a-7995-5867-90bb-8494dda28399
-- title:
--   Cov Skew: exists coords
-- statement:
--   The Cov Skew construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SkewHermitianAdelicCoverOfAdeleCover.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SkewHermitianAdelicCoverOfAdeleCover.lean#L57-L68

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_ef.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCover
import Theorems.hex_0f.hex_0c.Thm_GlobalTheory_AdelicMatrixLattice_exists_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.Eis.Conv.CovSkew
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]

theorem GlobalTheory.Eis.Conv.CovSkew.exists_coords (δ : E) (h : ∀ z : E, ∃ a b : F, z = a • (1 : E) + b • δ) (z : R ⊗[F] E) :
    ∃ u v : R, z = u ⊗ₜ[F] (1 : E) + v ⊗ₜ[F] δ := by sorry
