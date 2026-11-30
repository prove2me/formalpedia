-- Prove2me | Theorems.hex_5d.hex_ed.Thm_GroundTheory_LocalField_FormalGroup_natDegree_ltPoly
-- name    : GroundTheory.LocalField.FormalGroup.natDegree_ltPoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:58.155801+00:00
-- url     : https://prove2.me/theorems/5dedbe4b-e8f6-5664-8285-17bf0e19fa63
-- title:
--   Formal Group: nat Degree lt Poly
-- statement:
--   The Formal Group construction uses the nat Degree lt Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L95-L100

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.FormalGroup.natDegree_ltPoly (π : 𝒪[K]) : (ltPoly π).natDegree = Nat.card 𝓀[K] := by sorry
