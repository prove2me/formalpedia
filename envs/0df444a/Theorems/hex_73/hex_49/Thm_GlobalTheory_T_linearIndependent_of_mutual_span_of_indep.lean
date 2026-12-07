-- Prove2me | Theorems.hex_73.hex_49.Thm_GlobalTheory_T_linearIndependent_of_mutual_span_of_indep
-- name    : GlobalTheory.T.linearIndependent_of_mutual_span_of_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:51.461535+00:00
-- url     : https://prove2.me/theorems/73497651-408d-58cb-b6e5-047724e8738e
-- title:
--   T: linear Independent of mutual span of indep
-- statement:
--   The T construction uses the linear Independent of mutual span of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentOfMutualSpanOfIndepStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentOfMutualSpanOfIndepStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfMutualSpanOfIndep
import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_04.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentOfMutualSpanOfIndepStatement
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearIndependent_of_mutual_span_of_indep : ∀ (R W : Type) [CommRing R] [AddCommGroup W] (act : R →+ (W →+ W)), (∀ (r s : R) (w : W), act (r * s) w = act r (act s w)) → (∀ w : W, act 1 w = w) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b f : ι → W), (∀ d : ι → R, ∑ k, act (d k) (b k) = 0 → ∀ k, d k = 0) → (∀ i, ∃ d : ι → R, f i = ∑ k, act (d k) (b k)) → (∀ k, ∃ d : ι → R, b k = ∑ i, act (d i) (f i)) → ∀ d : ι → R, ∑ i, act (d i) (f i) = 0 → ∀ i, d i = 0 := by sorry
