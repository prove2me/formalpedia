-- Prove2me | Theorems.hex_9c.hex_63.Thm_GroundTheory_LocalField_Padic_exists_le_adjoin_rootsOfUnity
-- name    : GroundTheory.LocalField.Padic.exists_le_adjoin_rootsOfUnity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:10:05.585418+00:00
-- url     : https://prove2.me/theorems/9c63a310-c704-50ec-89df-20aa17958f77
-- title:
--   Padic: exists le adjoin roots Of Unity
-- statement:
--   The Padic construction uses the exists le adjoin roots Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L169-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L169-L189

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

theorem GroundTheory.LocalField.Padic.exists_le_adjoin_rootsOfUnity (L : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] L]
    [IsAbelianGalois ℚ_[p] L] :
    ∃ N : ℕ, 0 < N ∧ L ≤ adjoin ℚ_[p] {ζ : Ω | ζ ^ N = 1} := by sorry
