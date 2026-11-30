-- Prove2me | Theorems.hex_74.hex_fe.Thm_GroundTheory_LocalField_FormalGroup_aeval_derivative_ltPoly_ne_zero
-- name    : GroundTheory.LocalField.FormalGroup.aeval_derivative_ltPoly_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:47.244315+00:00
-- url     : https://prove2.me/theorems/74fe9422-ec48-58b9-9878-5217f31f91c1
-- title:
--   Formal Group: aeval derivative lt Poly ne zero
-- statement:
--   The Formal Group construction uses the aeval derivative lt Poly ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L180-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L180-L196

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
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.aeval_derivative_ltPoly_ne_zero (hπ : Irreducible π) {z : L} (hz : valuation L z < 1) :
    aeval z (derivative ((ltPoly π).map (algebraMap 𝒪[K] K))) ≠ 0 := by sorry
