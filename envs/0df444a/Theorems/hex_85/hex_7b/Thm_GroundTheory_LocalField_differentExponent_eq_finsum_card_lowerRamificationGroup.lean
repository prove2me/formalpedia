-- Prove2me | Theorems.hex_85.hex_7b.Thm_GroundTheory_LocalField_differentExponent_eq_finsum_card_lowerRamificationGroup
-- name    : GroundTheory.LocalField.differentExponent_eq_finsum_card_lowerRamificationGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:43.044131+00:00
-- url     : https://prove2.me/theorems/857b2173-34d4-5fa3-ab4a-9f247539b644
-- title:
--   Local Field: different Exponent eq finsum card lower Ramification Group
-- statement:
--   The Local Field construction uses the different Exponent eq finsum card lower Ramification Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/DifferentGalois.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/DifferentGalois.lean#L89-L101

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_a7.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinpolyProductMap
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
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
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.LocalField.differentExponent_eq_finsum_card_lowerRamificationGroup :
    differentExponent K L = ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) - 1) := by sorry
