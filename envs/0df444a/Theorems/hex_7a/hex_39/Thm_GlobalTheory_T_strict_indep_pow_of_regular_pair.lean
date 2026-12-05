-- Prove2me | Theorems.hex_7a.hex_39.Thm_GlobalTheory_T_strict_indep_pow_of_regular_pair
-- name    : GlobalTheory.T.strict_indep_pow_of_regular_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:35:00.311592+00:00
-- url     : https://prove2.me/theorems/7a392800-1493-52cd-a308-b94561e96bb4
-- title:
--   T: strict indep pow of regular pair
-- statement:
--   The T construction uses the strict indep pow of regular pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPairStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPairStatement.lean#L8-L9

import Mathlib
import Definitions.hex_62.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPair
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_95.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPairStatement
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strict_indep_pow_of_regular_pair : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A) (p q : S) (ι : Type) (b : ι → A), (∀ x : A, s p * x = 0 → x = 0) → (∀ x : A, s p ∣ s q * x → s p ∣ x) → (∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (Ideal.span {p} ⊔ Ideal.span {q}).map s → ∀ i, a i ∈ Ideal.span {p} ⊔ Ideal.span {q}) → ∀ n : ℕ, ∃ m : ℕ, ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ ((Ideal.span {p} ⊔ Ideal.span {q}) ^ m).map s → ∀ i, a i ∈ (Ideal.span {p} ⊔ Ideal.span {q}) ^ n := by sorry
