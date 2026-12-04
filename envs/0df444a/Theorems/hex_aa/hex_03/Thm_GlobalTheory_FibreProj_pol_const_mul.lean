-- Prove2me | Theorems.hex_aa.hex_03.Thm_GlobalTheory_FibreProj_pol_const_mul
-- name    : GlobalTheory.FibreProj.pol_const_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:54:45.932484+00:00
-- url     : https://prove2.me/theorems/aa03a73b-d8b8-506e-913e-e6bc2ac289d4
-- title:
--   Fibre Proj: pol const mul
-- statement:
--   The Fibre Proj construction uses the pol const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L45-L46

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.FibreProj
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.FibreProj.pol_const_mul (a : ℝ) (φ : (ι → ℤ) → ℝ) : pol (fun n => a * φ n) = a * pol φ := by sorry
