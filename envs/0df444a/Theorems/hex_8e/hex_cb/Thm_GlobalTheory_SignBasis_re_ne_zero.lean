-- Prove2me | Theorems.hex_8e.hex_cb.Thm_GlobalTheory_SignBasis_re_ne_zero
-- name    : GlobalTheory.SignBasis.re_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:46.660767+00:00
-- url     : https://prove2.me/theorems/8ecbcde0-e342-5e90-beaf-64176885fbe4
-- title:
--   Sign Basis: re ne zero
-- statement:
--   The Sign Basis construction uses the re ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L33-L46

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

theorem GlobalTheory.SignBasis.re_ne_zero (h : M →ₗ⋆[E] M →ₗ[E] E) (hs : h.IsSymm) (hn : h.Nondegenerate) (b : Module.Basis ι E M)
    (hb : ∀ i j, i ≠ j → h (b i) (b j) = 0)
    (t : E →+* ℂ) (ht : ∀ a, t (star a) = starRingEnd ℂ (t a)) (i : ι) : (t (h (b i) (b i))).re ≠ 0 := by sorry
