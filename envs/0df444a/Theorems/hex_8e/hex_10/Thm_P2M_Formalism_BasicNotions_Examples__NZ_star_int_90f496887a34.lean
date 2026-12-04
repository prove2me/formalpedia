-- Prove2me | Theorems.hex_8e.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__NZ_star_int_90f496887a34
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_star_int_90f496887a34
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:03.325812+00:00
-- url     : https://prove2.me/theorems/8e10cbc8-82eb-5620-ba74-ece390f73420
-- title:
--   P2 M Formalism Basic Notions Examples  NZ star int 90f496887a34: P2 M Formalism Basic Notions Examples  NZ star int 90f496887a34
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ star int 90f496887a34 construction uses the P2 M Formalism Basic Notions Examples  NZ star int 90f496887a34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L22-L23

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ)
  (hstar : ∀ z, σ (star z) = starRingEnd ℂ (σ z)) {n : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b : OrthonormalBasis (Fin n) ℂ V)

theorem P2M_Formalism_BasicNotions_Examples__NZ_star_int_90f496887a34 (c : 𝓞 K) : ∃ c' : 𝓞 K, star (c : K) = (c' : K) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«star_int» := P2M_Formalism_BasicNotions_Examples__NZ_star_int_90f496887a34
