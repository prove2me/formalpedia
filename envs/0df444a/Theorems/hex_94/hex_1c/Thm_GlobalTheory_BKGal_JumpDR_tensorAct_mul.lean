-- Prove2me | Theorems.hex_94.hex_1c.Thm_GlobalTheory_BKGal_JumpDR_tensorAct_mul
-- name    : GlobalTheory.BKGal.JumpDR.tensorAct_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:52.343197+00:00
-- url     : https://prove2.me/theorems/941c935a-0585-5485-aeb4-6416c3e3ea75
-- title:
--   Jump DR: tensor Act mul
-- statement:
--   The Jump DR construction uses the tensor Act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionMulOne.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionMulOne.lean#L16-L33

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_c4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOne
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR
variable {R O B K V C : Type} [CommSemiring R] [Semiring O] [Algebra R O] [Semiring B] [Algebra R B]
  [CommSemiring K] [AddCommMonoid V] [Module K V] [Semiring C] [Module K C]

theorem GlobalTheory.BKGal.JumpDR.tensorAct_mul (s : O → V → V) (φ : B →+* C)
    (act : O ⊗[R] B →+ (V ⊗[K] C →+ V ⊗[K] C))
    (hs : ∀ (o o' : O) (v : V), s (o * o') v = s o (s o' v))
    (h : ∀ (o : O) (b : B) (v : V) (c : C), act (o ⊗ₜ[R] b) (v ⊗ₜ[K] c) = s o v ⊗ₜ[K] (φ b * c))
    (d d' : O ⊗[R] B) (w : V ⊗[K] C) : act (d * d') w = act d (act d' w) := by sorry
