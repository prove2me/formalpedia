-- Prove2me | Theorems.hex_55.hex_b3.Thm_GlobalTheory_BCT_KapMul_exists_nrm_eq
-- name    : GlobalTheory.BCT.KapMul.exists_nrm_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:55.643068+00:00
-- url     : https://prove2.me/theorems/55b3a4c6-d1a5-5203-9db1-81fecd943613
-- title:
--   Kap Mul: exists nrm eq
-- statement:
--   The Kap Mul construction uses the exists nrm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L297-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L297-L336

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.BCT.KapMul.exists_nrm_eq {K : Type} [Field K] [StarRing K] {n : ℕ}
    (hinf : {u : K | ∃ c : K, star c ≠ 0 ∧ u * star c = c}.Infinite) (N : Matrix (Fin n) (Fin n) K)
    (hs : N.charpoly.Separable) (hd : IsUnit N.det) (hN : (N⁻¹)ᴴ.charpoly = N.charpoly) :
    ∃ δ : GL (Fin n) K, GlobalTheory.Tw.nrm δ.val = N := by sorry
