-- Prove2me | Theorems.hex_a1.hex_36.Thm_GlobalTheory_BCT_KapMul_normOne_blk
-- name    : GlobalTheory.BCT.KapMul.normOne_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:17.460176+00:00
-- url     : https://prove2.me/theorems/a136bdad-3020-5849-9e25-1a80a9e2266b
-- title:
--   Kap Mul: norm One blk
-- statement:
--   The Kap Mul construction uses the norm One blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L237-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L237-L266

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {R : Type} [CommRing R] {n a b : ℕ}
variable (h : Matrix (Fin n) (Fin a ⊕ Fin b) R) (h' : Matrix (Fin a ⊕ Fin b) (Fin n) R) (h1 : h * h' = 1)
    (h2 : h' * h = 1)

theorem GlobalTheory.BCT.KapMul.normOne_blk (c : R →+* R) (N₁ : GL (Fin a) R) (N₂ : GL (Fin b) R) (P₁ P₂ : R[X]) (hP : IsCoprime P₁ P₂)
    (e₁ : aeval N₁.val P₁ = 0) (e₂ : aeval N₂.val P₂ = 0) (e₁' : aeval (N₁⁻¹).val (P₁.map c) = 0)
    (e₂' : aeval (N₂⁻¹).val (P₂.map c) = 0) (g : GL (Fin n) R) :
    NormOne c (blkGL h h' h1 h2 (N₁, N₂)) g.val ↔
      ∃ x y, NormOne c N₁ x.val ∧ NormOne c N₂ y.val ∧ blkGL h h' h1 h2 (x, y) = g := by sorry
