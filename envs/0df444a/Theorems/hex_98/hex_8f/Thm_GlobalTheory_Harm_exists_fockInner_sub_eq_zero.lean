-- Prove2me | Theorems.hex_98.hex_8f.Thm_GlobalTheory_Harm_exists_fockInner_sub_eq_zero
-- name    : GlobalTheory.Harm.exists_fockInner_sub_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:01:43.351092+00:00
-- url     : https://prove2.me/theorems/988f9d62-d338-4f93-8dbd-d668ca258f65
-- title:
--   Harm: exists fock Inner sub eq zero
-- statement:
--   The Harm construction uses the exists fock Inner sub eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean#L94-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean#L94-L116

import Mathlib
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Topology Filter
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
variable {T κ : Type*} [Fintype T] [Fintype κ] {p q : ℕ}

theorem GlobalTheory.Harm.exists_fockInner_sub_eq_zero {σ : Type*} (W : Submodule ℂ (MvPolynomial σ ℂ))
    [FiniteDimensional ℂ W] (P : MvPolynomial σ ℂ) :
    ∃ Q ∈ W, ∀ w ∈ W, fockInner (P - Q) w = 0 := by sorry
