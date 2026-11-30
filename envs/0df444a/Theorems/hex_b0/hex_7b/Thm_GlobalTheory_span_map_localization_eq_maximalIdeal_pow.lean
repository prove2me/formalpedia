-- Prove2me | Theorems.hex_b0.hex_7b.Thm_GlobalTheory_span_map_localization_eq_maximalIdeal_pow
-- name    : GlobalTheory.span_map_localization_eq_maximalIdeal_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:10.288627+00:00
-- url     : https://prove2.me/theorems/b07bee01-167c-476c-b3a1-98b112d7bcd7
-- title:
--   Global Theory: span map localization eq maximal Ideal pow
-- statement:
--   The Global Theory construction uses the span map localization eq maximal Ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalHeightOneLocalization.lean#L24-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalHeightOneLocalization.lean#L24-L69

import Mathlib
import Definitions.hex_b4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.span_map_localization_eq_maximalIdeal_pow {R : Type} [CommRing R] [IsDomain R]
    (Q : Ideal R) [Q.IsPrime] (hV : IsDiscreteValuationRing (Localization.AtPrime Q))
    {W : Type} [CommRing W] [IsDomain W] (ϖ : W) (hϖ : Irreducible ϖ) (g : R →+* W)
    (hg : Function.Injective g) (hu : ∀ r, r ∉ Q → IsUnit (g r))
    (hπ : ∃ π ∈ Q, Associated (g π) ϖ) (h : R) (hh : h ≠ 0) (n : ℕ)
    (hn : Associated (g h) (ϖ ^ n)) :
    (Ideal.span {h}).map (algebraMap R (Localization.AtPrime Q)) =
      maximalIdeal (Localization.AtPrime Q) ^ n := by sorry
