-- Prove2me | Theorems.hex_8e.hex_2b.Thm_GlobalTheory_FibreProj_pol_sub
-- name    : GlobalTheory.FibreProj.pol_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:56:31.084891+00:00
-- url     : https://prove2.me/theorems/8e2b2ef9-de07-501b-975c-8b70a66d0045
-- title:
--   Fibre Proj: pol sub
-- statement:
--   The Fibre Proj construction uses the pol sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L42-L43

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

theorem GlobalTheory.FibreProj.pol_sub (φ ψ : (ι → ℤ) → ℝ) : pol (fun n => φ n - ψ n) = pol φ - pol ψ := by sorry
