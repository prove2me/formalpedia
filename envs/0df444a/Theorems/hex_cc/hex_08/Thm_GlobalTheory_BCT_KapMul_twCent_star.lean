-- Prove2me | Theorems.hex_cc.hex_08.Thm_GlobalTheory_BCT_KapMul_twCent_star
-- name    : GlobalTheory.BCT.KapMul.twCent_star
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:55.298371+00:00
-- url     : https://prove2.me/theorems/cc08df46-4396-5586-9aa5-7b6d5aaf5db3
-- title:
--   Kap Mul: tw Cent star
-- statement:
--   The Kap Mul construction uses the tw Cent star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L139-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L139-L162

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

theorem GlobalTheory.BCT.KapMul.twCent_star [StarRing R] (δ : GL (Fin n) R)
    (hs : (δ * thetaGL n (starRingEnd R) δ).val.charpoly.Separable) :
    (∀ g, g ∈ twCent (thetaGL n (starRingEnd R)) δ ↔
      NormOne (starRingEnd R) (δ * thetaGL n (starRingEnd R) δ) g.val) ∧
    ∀ f : R[X], aeval (δ * thetaGL n (starRingEnd R) δ).val f = 0 →
      aeval ((δ * thetaGL n (starRingEnd R) δ)⁻¹).val (f.map (starRingEnd R)) = 0 := by sorry
