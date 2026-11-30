-- Prove2me | Theorems.hex_4d.hex_09.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_mem_oB_7d0bd36c3d97
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_jB_mem_oB_7d0bd36c3d97
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:04:11.758874+00:00
-- url     : https://prove2.me/theorems/4d09a6dc-ef88-4801-a9a4-a420b914076a
-- title:
--   P2 M Formalism Basic Notions Examples  NZ j B mem o B 7d0bd36c3d97: P2 M Formalism Basic Notions Examples  NZ j B mem o B 7d0bd36c3d97
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ j B mem o B 7d0bd36c3d97 construction uses the P2 M Formalism Basic Notions Examples  NZ j B mem o B 7d0bd36c3d97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L103-L118

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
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
open NumberField IsDedekindDomain Formalism.BasicNotions

theorem P2M_Formalism_BasicNotions_Examples__NZ_jB_mem_oB_7d0bd36c3d97 {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ) {n : ℕ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b : OrthonormalBasis (Fin n) ℂ V)
    {O : Type} [CommRing O] (f : O →+* K) (hf : ∀ z : K, (∃ y, f y = z) ↔ ∃ c : 𝓞 K, z = (c : K))
    (x : Fin n → K) : jB σ b x ∈ (oB b (σ.comp f)).carrier ↔ x ∈ (_root_.Formalism.BasicNotions.Examples₂.NZ.stdH K n).L := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«jB_mem_oB» := P2M_Formalism_BasicNotions_Examples__NZ_jB_mem_oB_7d0bd36c3d97
