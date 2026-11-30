-- Prove2me | Theorems.hex_a6.hex_3f.Thm_GroundTheory_LocalField_FormalGroup_separable_ltPolyIter
-- name    : GroundTheory.LocalField.FormalGroup.separable_ltPolyIter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:59.502125+00:00
-- url     : https://prove2.me/theorems/a63fffca-7cfa-5476-8b51-b1b1bca0d91f
-- title:
--   Formal Group: separable lt Poly Iter
-- statement:
--   The Formal Group construction uses the separable lt Poly Iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L240-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L240-L248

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

theorem GroundTheory.LocalField.FormalGroup.separable_ltPolyIter (hπ : Irreducible π) (n : ℕ) :
    ((ltPolyIter π n).map (algebraMap 𝒪[K] K)).Separable := by sorry
