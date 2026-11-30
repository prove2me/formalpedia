-- Prove2me | Theorems.hex_8c.hex_7b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum_caf972bb8688
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum_caf972bb8688
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:58:11.701532+00:00
-- url     : https://prove2.me/theorems/8c7bfab5-1f4c-477d-a816-d221a0413082
-- title:
--   P2 M Formalism Basic Notions Examples  NZ ev S e Sum caf972bb8688: P2 M Formalism Basic Notions Examples  NZ ev S e Sum caf972bb8688
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ ev S e Sum caf972bb8688 construction uses the P2 M Formalism Basic Notions Examples  NZ ev S e Sum caf972bb8688 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeF.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeF.lean#L55-L68

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_0d.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeC
import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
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
open MonoidAlgebra
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K]
variable {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
variable {L : I → Type} [∀ i, Fintype (L i)] (E : ∀ i, L i → MonoidAlgebra K (G i)) (S : (∀ i, L i) → Prop)

theorem P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum_caf972bb8688 (ψ : ∀ i, G i → K) (b : ∀ i, L i) (hb : S b)
    (hδ : ∀ i l, evS (ψ i) (E i l) = if l = b i then 1 else 0) :
    evS (fun g : ∀ i, G i => ∏ i, ψ i (g i)) (eSum E S) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«evS_eSum» := P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum_caf972bb8688
