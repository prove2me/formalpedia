-- Prove2me | Theorems.hex_9e.hex_42.Thm_GroundTheory_LocalField_Padic_unramifiedTower_le_adjoin_rootsOfUnity
-- name    : GroundTheory.LocalField.Padic.unramifiedTower_le_adjoin_rootsOfUnity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:04:34.369982+00:00
-- url     : https://prove2.me/theorems/9e42e1ce-0956-52f8-bbfb-8eff39f5eb6a
-- title:
--   Padic: unramified Tower le adjoin roots Of Unity
-- statement:
--   The Padic construction uses the unramified Tower le adjoin roots Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L161-L167

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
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
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
open Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosed Ω] [Algebra.IsSeparable ℚ_[p] Ω]
omit [Algebra.IsSeparable ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.unramifiedTower_le_adjoin_rootsOfUnity (m : ℕ) :
    unramifiedTower ℚ_[p] Ω m ≤
      adjoin ℚ_[p] {ζ : Ω | ζ ^ (p ^ (m + 1).factorial - 1) = 1} := by sorry
