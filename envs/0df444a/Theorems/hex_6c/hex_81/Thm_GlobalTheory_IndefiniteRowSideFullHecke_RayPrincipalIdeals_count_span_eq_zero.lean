-- Prove2me | Theorems.hex_6c.hex_81.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RayPrincipalIdeals_count_span_eq_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals.count_span_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:29.352708+00:00
-- url     : https://prove2.me/theorems/6c8118e4-a750-53b6-a6e6-384e4f1975d0
-- title:
--   Ray Principal Ideals: count span eq zero
-- statement:
--   The Ray Principal Ideals construction uses the count span eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/RayPrincipalIdeals.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/RayPrincipalIdeals.lean#L51-L62

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals.count_span_eq_zero {𝔪 : Ideal (𝓞 K)} {a : 𝓞 K} (ha : a ≠ 0) (h : IsCoprime (Ideal.span {a}) 𝔪)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp : 𝔭.asIdeal ∣ 𝔪) :
    FractionalIdeal.count K 𝔭 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)) = 0 := by sorry
