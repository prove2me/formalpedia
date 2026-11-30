-- Prove2me | Theorems.hex_bb.hex_e9.Thm_GlobalTheory_GenPert_exists_valuationSubring_algebraicIndependent_maximalIdeal
-- name    : GlobalTheory.GenPert.exists_valuationSubring_algebraicIndependent_maximalIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:56:51.052538+00:00
-- url     : https://prove2.me/theorems/bbe9a002-bd9c-4984-b85c-4e9ccfc251c8
-- title:
--   Gen Pert: exists valuation Subring algebraic Independent maximal Ideal
-- statement:
--   The Gen Pert construction uses the exists valuation Subring algebraic Independent maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsValuationIndependentMaximal.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsValuationIndependentMaximal.lean#L8-L32

import Mathlib
import Definitions.hex_0f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationSubringCentre
import Definitions.hex_74.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationIndependentMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GenPert
open MvPolynomial

theorem GlobalTheory.GenPert.exists_valuationSubring_algebraicIndependent_maximalIdeal :
    ∀ (K : Type) [Field K] (J : Type) [Fintype J], ∃ (Ω : Type) (_ : Field Ω) (R : ValuationSubring Ω)
    (ι : K →+* R) (s : J → R), (∀ j, s j ∈ IsLocalRing.maximalIdeal R) ∧
      (letI : Algebra K Ω := (R.subtype.comp ι).toAlgebra; AlgebraicIndependent K fun j => (s j : Ω)) := by sorry
