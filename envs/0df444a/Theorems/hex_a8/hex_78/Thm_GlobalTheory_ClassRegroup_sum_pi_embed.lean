-- Prove2me | Theorems.hex_a8.hex_78.Thm_GlobalTheory_ClassRegroup_sum_pi_embed
-- name    : GlobalTheory.ClassRegroup.sum_pi_embed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:13:23.457689+00:00
-- url     : https://prove2.me/theorems/a8787581-1ad5-5ff7-80f9-e725a7b3b6ed
-- title:
--   Class Regroup: sum pi embed
-- statement:
--   The Class Regroup construction uses the sum pi embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L214-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L214-L229

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup

theorem GlobalTheory.ClassRegroup.sum_pi_embed {ι : Type} [Fintype ι] [DecidableEq ι] {A C : ι → Type} [∀ u, Fintype (A u)] [∀ u, Fintype (C u)]
    [∀ u, DecidableEq (C u)] (j : ∀ u, A u → C u) (hj : ∀ u, Function.Injective (j u)) (w : ∀ u, C u → ℂ)
    (hw : ∀ u c, (∀ a, j u a ≠ c) → w u c = 0) (F : (∀ u, C u) → ℂ) :
    ∑ γ, (∏ u, w u (γ u)) * F γ = ∑ α : (∀ u, A u), (∏ u, w u (j u (α u))) * F (fun u => j u (α u)) := by sorry
