-- Prove2me | Theorems.hex_66.hex_2b.Thm_P2M_Formalism_BasicNotions_Examples__central_of_support_31c98416d82b
-- name    : P2M_Formalism_BasicNotions_Examples__central_of_support_31c98416d82b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:34.866477+00:00
-- url     : https://prove2.me/theorems/662b1ffc-e0ac-51fd-985b-69b6f6d133f7
-- title:
--   P2 M Formalism Basic Notions Examples  central of support 31c98416d82b: P2 M Formalism Basic Notions Examples  central of support 31c98416d82b
-- statement:
--   The P2 M Formalism Basic Notions Examples  central of support 31c98416d82b construction uses the P2 M Formalism Basic Notions Examples  central of support 31c98416d82b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean#L98-L106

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

theorem P2M_Formalism_BasicNotions_Examples__central_of_support_31c98416d82b {G : Type} [Group G] (z : MonoidAlgebra ℂ G)
    (h : ∀ g, g ≠ 1 → z.coeff g = 0) : z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«central_of_support» := P2M_Formalism_BasicNotions_Examples__central_of_support_31c98416d82b
