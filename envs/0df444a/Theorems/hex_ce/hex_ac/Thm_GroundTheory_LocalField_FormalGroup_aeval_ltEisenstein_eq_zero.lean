-- Prove2me | Theorems.hex_ce.hex_ac.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltEisenstein_eq_zero
-- name    : GroundTheory.LocalField.FormalGroup.aeval_ltEisenstein_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:34:50.771307+00:00
-- url     : https://prove2.me/theorems/ceac9ba6-c759-46c9-925d-025e37dca391
-- title:
--   Formal Group: aeval lt Eisenstein eq zero
-- statement:
--   The Formal Group construction uses the aeval lt Eisenstein eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L492-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L492-L504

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

theorem GroundTheory.LocalField.FormalGroup.aeval_ltEisenstein_eq_zero {L : Type*} [Field L] [Algebra K L] {n : ℕ} {z : L}
    (h1 : aeval z ((ltPolyIter π (n + 1)).map (algebraMap 𝒪[K] K)) = 0)
    (h0 : aeval z ((ltPolyIter π n).map (algebraMap 𝒪[K] K)) ≠ 0) :
    aeval z ((ltEisenstein π n).map (algebraMap 𝒪[K] K)) = 0 := by sorry
