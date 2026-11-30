-- Prove2me | Theorems.hex_9f.hex_f0.Thm_GlobalTheory_ClassFin_RatClosure_ratClosure
-- name    : GlobalTheory.ClassFin.RatClosure.ratClosure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:35:05.317167+00:00
-- url     : https://prove2.me/theorems/9ff0ef15-6a15-5c6a-81fe-005d5186251d
-- title:
--   Rat Closure: rat Closure
-- statement:
--   The Rat Closure construction uses the rat Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosureOfAutStableSLGroup.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RatZariskiClosureOfAutStableSLGroup.lean#L39-L53

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosureStatement
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosureOfAutStableSLGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.RatClosure
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.RatClosure.ratClosure : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → IsQGroup (pts Γ ℂ) ∧ vanI (pts Γ ℂ) = vanI Γ ∧ Submodule.span ℂ (pts Γ ℂ) = Submodule.span ℂ Γ := by sorry
