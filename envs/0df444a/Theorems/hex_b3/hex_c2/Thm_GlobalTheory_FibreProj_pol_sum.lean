-- Prove2me | Theorems.hex_b3.hex_c2.Thm_GlobalTheory_FibreProj_pol_sum
-- name    : GlobalTheory.FibreProj.pol_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:55:47.117519+00:00
-- url     : https://prove2.me/theorems/b3c2cf8c-7def-5838-aeef-05c43b1af092
-- title:
--   Fibre Proj: pol sum
-- statement:
--   The Fibre Proj construction uses the pol sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L34-L40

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
set_option autoImplicit false
open MvPolynomial
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.FibreProj.pol_sum {J : Type} (T : Finset J)
    (φ : J → (ι → ℤ) → ℝ) :
    _root_.GlobalTheory.FibreProj.pol (fun n => ∑ j ∈ T, φ j n) =
      ∑ j ∈ T, _root_.GlobalTheory.FibreProj.pol (φ j) := by sorry
