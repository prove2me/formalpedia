-- Prove2me | Theorems.hex_be.hex_6b.Thm_GlobalTheory_EpsAdd_mergeHom_snd
-- name    : GlobalTheory.EpsAdd.mergeHom_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:09:08.599424+00:00
-- url     : https://prove2.me/theorems/be6bad7f-aa5d-51df-a525-44aaefc7b277
-- title:
--   Eps Add: merge Hom snd
-- statement:
--   The Eps Add construction uses the merge Hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsPartValueTranslateProdTangents.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsPartValueTranslateProdTangents.lean#L49-L49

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

theorem GlobalTheory.EpsAdd.mergeHom_snd (z : R2 S) : (mergeHom S z).snd = z.fst.snd + z.snd.fst := by sorry
