-- Prove2me | Theorems.hex_d8.hex_40.Thm_P2M_Formalism_BasicNotions_Examples__NZ_dual_std_0116d72042a0
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_dual_std_0116d72042a0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:03.27936+00:00
-- url     : https://prove2.me/theorems/d840996d-c7ca-54ea-98c4-dc38122b4d44
-- title:
--   P2 M Formalism Basic Notions Examples  NZ dual std 0116d72042a0: P2 M Formalism Basic Notions Examples  NZ dual std 0116d72042a0
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ dual std 0116d72042a0 construction uses the P2 M Formalism Basic Notions Examples  NZ dual std 0116d72042a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L27-L52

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
include hstar

theorem P2M_Formalism_BasicNotions_Examples__NZ_dual_std_0116d72042a0 (x : Fin n → K) :
    (∀ a ∈ (NZ.stdH K n).L, ∃ c : 𝓞 K, inner ℂ (jB σ b a) (jB σ b x) = σ (c : K)) ↔ x ∈ (NZ.stdH K n).L := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«dual_std» := P2M_Formalism_BasicNotions_Examples__NZ_dual_std_0116d72042a0
