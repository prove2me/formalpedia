-- Prove2me | Theorems.hex_a0.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_total
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wh_total
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:04:50.315634+00:00
-- url     : https://prove2.me/theorems/a0acd5e5-78f6-54eb-8a0b-2dea8336aaf5
-- title:
--   Pf: wh total
-- statement:
--   The Pf construction uses the wh total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L95-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L95-L110

import Definitions.hex_79.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_StdPolyEq
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {σ K : Type} [CommRing K] {J : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)] {B : J → Type}
  [∀ j, Fintype (B j)] {M : Type} [Fintype M]

theorem Formalism.MainNotions.ColumnSystems.Pf.wh_total (ω : σ → ℕ) {sR : MvPolynomial σ K} {dR : ℕ} (hR : IsWeightedHomogeneous ω sR dR)
    {sC : ∀ j, A j → MvPolynomial σ K} {dC : ∀ j, A j → ℕ} (hC : ∀ j a, IsWeightedHomogeneous ω (sC j a) (dC j a))
    {sH : ∀ j, B j → MvPolynomial σ K} {dH : ∀ j, B j → ℕ} (hH : ∀ j i, IsWeightedHomogeneous ω (sH j i) (dH j i))
    {sM : M → MvPolynomial σ K} {dM : M → ℕ} (hM : ∀ a, IsWeightedHomogeneous ω (sM a) (dM a))
    (lv : ∀ j, B j → ℕ) (mult : M → ℕ) :
    IsWeightedHomogeneous ω (sR * ((∏ j, ∏ a, sC j a) * ((∏ j, ∏ i, sH j i ^ lv j i) * ∏ a, sM a ^ mult a)))
      (dR + ((∑ j, ∑ a, dC j a) + ((∑ j, ∑ i, lv j i * dH j i) + ∑ a, mult a * dM a))) := by sorry
