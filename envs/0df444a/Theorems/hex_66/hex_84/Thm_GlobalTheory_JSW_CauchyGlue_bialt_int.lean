-- Prove2me | Theorems.hex_66.hex_84.Thm_GlobalTheory_JSW_CauchyGlue_bialt_int
-- name    : GlobalTheory.JSW.CauchyGlue.bialt_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:02.13887+00:00
-- url     : https://prove2.me/theorems/66840fe4-69b8-584a-b57d-736fc1b240b9
-- title:
--   Cauchy Glue: bialt int
-- statement:
--   The Cauchy Glue construction uses the bialt int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyIdentitySchurFormalDegree.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CauchyIdentitySchurFormalDegree.lean#L46-L55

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

theorem GlobalTheory.JSW.CauchyGlue.bialt_int (m : ℕ) (l : Fin m → ℕ) (hl : Antitone l) :
    schur m l * alternant ℤ m (staircase m) = alternant ℤ m (fun i => l i + staircase m i) := by sorry
