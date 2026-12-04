-- Prove2me | Theorems.hex_89.hex_e6.Thm_GlobalTheory_T_partial_rankinSelberg_product_conj_swap_real
-- name    : GlobalTheory.T.partial_rankinSelberg_product_conj_swap_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:43.577341+00:00
-- url     : https://prove2.me/theorems/89e61cf2-2b5c-5c68-b4af-ae33965ea358
-- title:
--   T: partial rankin Selberg product conj swap real
-- statement:
--   The T construction uses the partial rankin Selberg product conj swap real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PartialRankinSelbergProductConjSwapRealStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PartialRankinSelbergProductConjSwapRealStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapReal
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partial_rankinSelberg_product_conj_swap_real : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a b : ℕ) (σ : CG E a) (σ' : CG E b), σ.IsUnitary → σ'.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T σ → UnrOutside T σ' → ∀ x : ℝ, 1 < x → ∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ' σ (x : ℂ) w.1 = starRingEnd ℂ (∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ σ' (x : ℂ) w.1) := by sorry
