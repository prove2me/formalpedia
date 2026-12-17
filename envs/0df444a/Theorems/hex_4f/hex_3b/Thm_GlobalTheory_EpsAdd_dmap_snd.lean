-- Prove2me | Theorems.hex_4f.hex_3b.Thm_GlobalTheory_EpsAdd_dmap_snd
-- name    : GlobalTheory.EpsAdd.dmap_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:09:07.278717+00:00
-- url     : https://prove2.me/theorems/4f3b2c32-8b6b-5d13-b695-85da36fea198
-- title:
--   Eps Add: dmap snd
-- statement:
--   The Eps Add construction uses the dmap snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsPartValueTranslateProdTangents.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsPartValueTranslateProdTangents.lean#L44-L45

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfClosedPoint
import Definitions.hex_90.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfField
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_5f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsPartValueTranslateProdTangents
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EpsAdd
open GlobalTheory.VertSpanZero
variable {S : Type} [CommRing S]

theorem GlobalTheory.EpsAdd.dmap_snd {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : DualNumber A) :
    (dmap φ z).snd = φ z.snd := by sorry
