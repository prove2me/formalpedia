-- Prove2me | Theorems.hex_c7.hex_56.Thm_GlobalTheory_SignBasis_sum_pos_of_coord
-- name    : GlobalTheory.SignBasis.sum_pos_of_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:57:53.66587+00:00
-- url     : https://prove2.me/theorems/c7568df1-ec1f-528c-ae00-7a7b22ae6f62
-- title:
--   Sign Basis: sum pos of coord
-- statement:
--   The Sign Basis construction uses the sum pos of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L74-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L74-L86

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SignBasis
variable {E M ι : Type} [Field E] [StarRing E] [AddCommGroup M] [Module E M] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.SignBasis.sum_pos_of_coord (b : Module.Basis ι E M) (t : E →+* ℂ) (p : ι → Prop) (d : ι → ℝ) (hd : ∀ i, p i → 0 < d i)
    (x : M) (hx : x ∈ coordSub b p) (h0 : x ≠ 0) : 0 < ∑ i, Complex.normSq (t (b.repr x i)) * d i := by sorry
