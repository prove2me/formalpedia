-- Prove2me | Theorems.hex_80.hex_da.Thm_GroundTheory_LocalField_Padic_lubinTateField_le_adjoin_rootsOfUnity
-- name    : GroundTheory.LocalField.Padic.lubinTateField_le_adjoin_rootsOfUnity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:25:25.577132+00:00
-- url     : https://prove2.me/theorems/80da1a8b-ba33-509d-982b-50249c426d2a
-- title:
--   Padic: lubin Tate Field le adjoin roots Of Unity
-- statement:
--   The Padic construction uses the lubin Tate Field le adjoin roots Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L144-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L144-L153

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
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.lubinTateField_le_adjoin_rootsOfUnity (n : ℕ) :
    lubinTateField Ω (irreducible_natCast_integer p) (isLubinTateSeries_multiplicativeLTPoly p) n ≤
      adjoin ℚ_[p] {ζ : Ω | ζ ^ (p ^ n) = 1} := by sorry
