-- Prove2me | Theorems.hex_5b.hex_9d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_jB_1fa14b87d7f7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inner_jB_1fa14b87d7f7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:03.273526+00:00
-- url     : https://prove2.me/theorems/5b9df70c-53a4-54f8-911d-ed69d60cd42e
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inner j B 1fa14b87d7f7: P2 M Formalism Basic Notions Examples  NZ inner j B 1fa14b87d7f7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inner j B 1fa14b87d7f7 construction uses the P2 M Formalism Basic Notions Examples  NZ inner j B 1fa14b87d7f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowF.lean#L16-L20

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_inner_jB_1fa14b87d7f7 (a x : Fin n → K) :
    inner ℂ (jB σ b a) (jB σ b x) = ∑ i, starRingEnd ℂ (σ (a i)) * σ (x i) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inner_jB» := P2M_Formalism_BasicNotions_Examples__NZ_inner_jB_1fa14b87d7f7
