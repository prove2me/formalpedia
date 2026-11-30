-- Prove2me | Theorems.hex_4a.hex_0b.Thm_P2M_GroundTheory_LocalField_eval__of_mk_d79966272e0f
-- name    : P2M_GroundTheory_LocalField_eval__of_mk_d79966272e0f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:01:42.608062+00:00
-- url     : https://prove2.me/theorems/4a0b7465-ba6a-5c7c-9184-8aa4ed7d4c2b
-- title:
--   P2 M Ground Theory Local Field eval  of mk d79966272e0f: P2 M Ground Theory Local Field eval  of mk d79966272e0f
-- statement:
--   The P2 M Ground Theory Local Field eval  of mk d79966272e0f construction uses the P2 M Ground Theory Local Field eval  of mk d79966272e0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L261-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L261-L263

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {R : Type*} [CommRing R]

theorem P2M_GroundTheory_LocalField_eval__of_mk_d79966272e0f (f p q : Polynomial R) :
    Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.mk f q) p = AdjoinRoot.mk f (p.comp q) := by sorry

alias «GroundTheory».«LocalField».«eval₂_of_mk» := P2M_GroundTheory_LocalField_eval__of_mk_d79966272e0f
