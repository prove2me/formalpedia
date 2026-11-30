-- Prove2me | Theorems.hex_98.hex_94.Thm_P2M_GroundTheory_LocalField_FormalGroup_Hom_constantCoeff_eq_zero__3b2369d895ac
-- name    : P2M_GroundTheory_LocalField_FormalGroup_Hom_constantCoeff_eq_zero__3b2369d895ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:24:28.750905+00:00
-- url     : https://prove2.me/theorems/98942cf8-13f6-4c8b-9297-064f0489bca5
-- title:
--   P2 M Ground Theory Local Field Formal Group Hom constant Coeff eq zero  3b2369d895ac: P2 M Ground Theory Local Field Formal Group Hom constant Coeff eq zero  3b2369d895ac
-- statement:
--   The P2 M Ground Theory Local Field Formal Group Hom constant Coeff eq zero  3b2369d895ac construction uses the P2 M Ground Theory Local Field Formal Group Hom constant Coeff eq zero  3b2369d895ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L117-L118

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Hom

theorem P2M_GroundTheory_LocalField_FormalGroup_Hom_constantCoeff_eq_zero__3b2369d895ac (f : Hom F G) : constantCoeff f.toPowerSeries = 0 := by sorry

alias «GroundTheory».«LocalField».«FormalGroup».«Hom».«constantCoeff_eq_zero'» := P2M_GroundTheory_LocalField_FormalGroup_Hom_constantCoeff_eq_zero__3b2369d895ac
