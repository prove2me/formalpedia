-- Prove2me | Theorems.hex_8b.hex_e4.Thm_P2M_Formalism_BasicNotions_Examples__exampleNewtypes_idempotent_zero_cbbd15043f6e
-- name    : P2M_Formalism_BasicNotions_Examples__exampleNewtypes_idempotent_zero_cbbd15043f6e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:53.347486+00:00
-- url     : https://prove2.me/theorems/8be4ab9f-d729-5abd-99dd-8413d4ef839c
-- title:
--   P2 M Formalism Basic Notions Examples  example Newtypes idempotent zero cbbd15043f6e: P2 M Formalism Basic Notions Examples  example Newtypes idempotent zero cbbd15043f6e
-- statement:
--   The P2 M Formalism Basic Notions Examples  example Newtypes idempotent zero cbbd15043f6e construction uses the P2 M Formalism Basic Notions Examples  example Newtypes idempotent zero cbbd15043f6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean#L177-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean#L177-L191

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] Classical.propDecidable
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R) (h : NHyp H what₂)

theorem P2M_Formalism_BasicNotions_Examples__exampleNewtypes_idempotent_zero_cbbd15043f6e (ht htm teichC teichC_inj iota iota_inj) (g) :
    (toyNtypes H what₂ h ht htm teichC teichC_inj iota iota_inj).e0.coeff g = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exampleNewtypes_idempotent_zero» := P2M_Formalism_BasicNotions_Examples__exampleNewtypes_idempotent_zero_cbbd15043f6e
