-- Prove2me | Theorems.hex_da.hex_be.Thm_GlobalTheory_SignBasis_apply_eq_smul
-- name    : GlobalTheory.SignBasis.apply_eq_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:40:22.607828+00:00
-- url     : https://prove2.me/theorems/dabec0a4-4810-58c7-847c-c582b4f7f3b8
-- title:
--   Sign Basis: apply eq smul
-- statement:
--   The Sign Basis construction uses the apply eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L88-L96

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

theorem GlobalTheory.SignBasis.apply_eq_smul (b : Module.Basis ι E M) (p : ι → Prop) (s : Module.End E M) (c : E)
    (hs : ∀ i, p i → s (b i) = c • b i) (x : M) (hx : x ∈ coordSub b p) : s x = c • x := by sorry
