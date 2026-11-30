-- Prove2me | Theorems.hex_6f.hex_01.Thm_GroundTheory_LocalField_FormalGroup_isEisensteinAt_ltEisenstein
-- name    : GroundTheory.LocalField.FormalGroup.isEisensteinAt_ltEisenstein
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:02.413843+00:00
-- url     : https://prove2.me/theorems/6f01af2e-5e69-506d-bc6b-b31cee2b26ac
-- title:
--   Formal Group: is Eisenstein At lt Eisenstein
-- statement:
--   The Formal Group construction uses the is Eisenstein At lt Eisenstein property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L468-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L468-L490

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
  {π : 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.isEisensteinAt_ltEisenstein (hπ : Irreducible π) (n : ℕ) :
    (ltEisenstein π n).IsEisensteinAt (IsLocalRing.maximalIdeal 𝒪[K]) := by sorry
