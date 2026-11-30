-- Prove2me | Theorems.hex_73.hex_66.Thm_GlobalTheory_T_fixed_of_fixed_by_delta_gamma_lifts
-- name    : GlobalTheory.T.fixed_of_fixed_by_delta_gamma_lifts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:33:33.073237+00:00
-- url     : https://prove2.me/theorems/73661730-f20a-5c28-af39-47c633b5682c
-- title:
--   T: fixed of fixed by delta gamma lifts
-- statement:
--   The T construction uses the fixed of fixed by delta gamma lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedOfFixedByDeltaGammaLiftsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedOfFixedByDeltaGammaLiftsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLifts
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixed_of_fixed_by_delta_gamma_lifts : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → (((S.W H).DelF.card : ℕ) : k) ≠ 0 ∧ ∀ γ : (S.W H).Gam, ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) (q : ↥T.L.T →ₗ[S.O] (Fin A.m → k)), Onto T A q → ∀ t : Fin A.m → k, (∀ g, ((S.W H).resΓ g ∈ (S.W H).DelF ∨ (S.W H).resΓ g = γ) → A.ρ g t = t) → ∀ g, A.ρ g t = t := by sorry
