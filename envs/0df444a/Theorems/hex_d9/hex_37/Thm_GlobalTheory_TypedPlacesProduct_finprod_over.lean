-- Prove2me | Theorems.hex_d9.hex_37.Thm_GlobalTheory_TypedPlacesProduct_finprod_over
-- name    : GlobalTheory.TypedPlacesProduct.finprod_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:38.347517+00:00
-- url     : https://prove2.me/theorems/d93736e5-3b45-533d-a65d-acea81813469
-- title:
--   Typed Places Product: finprod over
-- statement:
--   The Typed Places Product construction uses the finprod over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinprodPlacesOverTypePrimesSplit.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinprodPlacesOverTypePrimesSplit.lean#L20-L33

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypedPlacesProduct

theorem GlobalTheory.TypedPlacesProduct.finprod_over {K : Type*} [Field K] [NumberField K] {n f : ℕ} (hn : n ≠ 0) (φ : ℝ → ℝ)
    (hc : Nat.card {v : HeightOneSpectrum (𝓞 K) // ((n : ℕ) : 𝓞 K) ∈ v.asIdeal} = f)
    (hq : ∀ v : HeightOneSpectrum (𝓞 K), ((n : ℕ) : 𝓞 K) ∈ v.asIdeal →
      Nat.card (𝓞 K ⧸ v.asIdeal) = n) :
    (∏ᶠ p ∈ {p : HeightOneSpectrum (𝓞 K) | ((n : ℕ) : 𝓞 K) ∈ p.asIdeal},
      φ (Ideal.absNorm p.asIdeal : ℝ)) = φ n ^ f := by sorry
