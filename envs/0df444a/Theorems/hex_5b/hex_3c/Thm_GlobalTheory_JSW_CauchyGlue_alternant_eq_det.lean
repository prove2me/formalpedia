-- Prove2me | Theorems.hex_5b.hex_3c.Thm_GlobalTheory_JSW_CauchyGlue_alternant_eq_det
-- name    : GlobalTheory.JSW.CauchyGlue.alternant_eq_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:53:51.031164+00:00
-- url     : https://prove2.me/theorems/5b3c8c4d-525d-5b25-9545-d814937ecb39
-- title:
--   Cauchy Glue: alternant eq det
-- statement:
--   The Cauchy Glue construction uses the alternant eq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyIdentitySchurFormalDegree.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyIdentitySchurFormalDegree.lean#L28-L31

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacobiTrudiAlternantExpansionStatement
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement
import Definitions.hex_ba.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.CauchyGlue

theorem GlobalTheory.JSW.CauchyGlue.alternant_eq_det (A : Type*) [CommRing A] (m : ℕ) (μ : Fin m → ℕ) :
    alternant A m μ = Matrix.det (Matrix.of fun i j : Fin m => (X i : MvPolynomial (Fin m) A) ^ μ j) := by sorry
