-- Prove2me | Theorems.hex_5e.hex_61.Thm_GlobalTheory_BCT_KapMul_twCent_iff
-- name    : GlobalTheory.BCT.KapMul.twCent_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:44.86249+00:00
-- url     : https://prove2.me/theorems/5e614782-aee0-5198-b713-bb2584aa1bd9
-- title:
--   Kap Mul: tw Cent iff
-- statement:
--   The Kap Mul construction uses the tw Cent iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L164-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L164-L175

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

theorem GlobalTheory.BCT.KapMul.twCent_iff (c : R →+* R) (hc : ∀ x, c (c x) = x) (δ : GL (Fin n) R)
    (hs : (δ * thetaGL n c δ).val.charpoly.Separable) :
    (∀ g, g ∈ twCent (thetaGL n c) δ ↔ NormOne c (δ * thetaGL n c δ) g.val) ∧
    ∀ f : R[X], aeval (δ * thetaGL n c δ).val f = 0 → aeval ((δ * thetaGL n c δ)⁻¹).val (f.map c) = 0 := by sorry
