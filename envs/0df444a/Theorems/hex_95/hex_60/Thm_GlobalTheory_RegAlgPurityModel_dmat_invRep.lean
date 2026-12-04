-- Prove2me | Theorems.hex_95.hex_60.Thm_GlobalTheory_RegAlgPurityModel_dmat_invRep
-- name    : GlobalTheory.RegAlgPurityModel.dmat_invRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:25:31.219805+00:00
-- url     : https://prove2.me/theorems/95604f23-cd25-5581-9a0a-10a65ed95f8a
-- title:
--   Reg Alg Purity Model: dmat inv Rep
-- statement:
--   The Reg Alg Purity Model construction uses the dmat inv Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsCohomologicalRankOne.lean#L82-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsCohomologicalRankOne.lean#L82-L101

import Mathlib
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegAlgPurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.RegAlgPurityModel.dmat_invRep (χ : HChar E) (n : (E →+* ℂ) → ℤ) (h : ∀ τ, expo χ τ = n τ) (X : Lie E 1) :
    (invRep χ n h).dmat X = Matrix.scalar (Fin 1) (dchi χ⁻¹ (Matrix.of X).trace) := by sorry
