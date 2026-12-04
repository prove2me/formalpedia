-- Prove2me | Theorems.hex_53.hex_b0.Thm_GlobalTheory_FibreProj_pol_mix
-- name    : GlobalTheory.FibreProj.pol_mix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:56:14.401576+00:00
-- url     : https://prove2.me/theorems/53b03405-f410-55ca-b942-4c6e3fd52df6
-- title:
--   Fibre Proj: pol mix
-- statement:
--   The Fibre Proj construction uses the pol mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolEqMultiDiff.lean#L195-L200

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

theorem GlobalTheory.FibreProj.pol_mix (Φ : MvPolynomial (Option ι) ℝ →ₗ[ℝ] ℝ) {D : ℕ} (hD : Fintype.card ι = D) :
    pol (fun n : ι → ℤ => Φ (X none * rename some (lin fun i => (n i : ℝ)) ^ D)) =
      D.factorial * Φ (∏ o, X o) := by sorry
