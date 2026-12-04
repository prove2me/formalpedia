-- Prove2me | Theorems.hex_af.hex_bd.Thm_GlobalTheory_RSConj_partial_conj
-- name    : GlobalTheory.RSConj.partial_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:07.772905+00:00
-- url     : https://prove2.me/theorems/afbdbfbe-aac3-54d5-b366-9559f9e6eee5
-- title:
--   RSConj: partial conj
-- statement:
--   The RSConj construction uses the partial conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PartialRankinSelbergProductConjSwapReal.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PartialRankinSelbergProductConjSwapReal.lean#L45-L53

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_5c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
noncomputable section
open GlobalTheory GlobalTheory.RSConj

theorem GlobalTheory.RSConj.partial_conj : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a b : ℕ) (σ : CG E a) (σ' : CG E b),
    σ.IsUnitary → σ'.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T σ → UnrOutside T σ' →
    ∀ x : ℝ, 1 < x → ∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ' σ (x : ℂ) w.1 =
      starRingEnd ℂ (∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ σ' (x : ℂ) w.1) := by sorry
