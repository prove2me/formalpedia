-- Prove2me | Theorems.hex_55.hex_a9.Thm_GlobalTheory_OneFormTest_injective_and_rat
-- name    : GlobalTheory.OneFormTest.injective_and_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:21.872791+00:00
-- url     : https://prove2.me/theorems/55a9600e-573b-5203-99cc-3bcb80acce50
-- title:
--   One Form Test: injective and rat
-- statement:
--   The One Form Test construction uses the injective and rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L105-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L105-L131

import Mathlib
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneFormTest
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : InfinitePlace K) {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.OneFormTest.injective_and_rat {n d : ℕ} (ψ : Fin n → E →ₗ[ℂ] ℂ) (hψ : ∀ e, (∀ a, ψ a e = 0) → e = 0)
    (ι : (Fin d → ℂ) →ₗ[ℂ] E) (h : ∀ x a, ∃ z : K, v.embedding z = ψ a (ι (cpt v.embedding x)))
    (hι : ∀ x : Fin d → K, ι (cpt v.embedding x) = 0 → x = 0) :
    Function.Injective ι ∧
      ∀ w, (∀ a, ∃ z : K, v.embedding z = ψ a (ι w)) → ∃ y : Fin d → K, cpt v.embedding y = w := by sorry
