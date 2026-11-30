-- Prove2me | Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
-- name    : GroundTheory.LocalField.FormalGroup.ltPolyIter_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:00.301194+00:00
-- url     : https://prove2.me/theorems/d215ef14-2904-5bd4-9fc5-715844beff51
-- title:
--   Formal Group: lt Poly Iter succ
-- statement:
--   The Formal Group construction uses the lt Poly Iter succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L59-L60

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

theorem GroundTheory.LocalField.FormalGroup.ltPolyIter_succ (π : 𝒪[K]) (n : ℕ) :
    ltPolyIter π (n + 1) = (ltPoly π).comp (ltPolyIter π n) := by sorry
