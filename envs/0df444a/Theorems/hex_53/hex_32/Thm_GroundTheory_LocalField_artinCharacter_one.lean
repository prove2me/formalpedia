-- Prove2me | Theorems.hex_53.hex_32.Thm_GroundTheory_LocalField_artinCharacter_one
-- name    : GroundTheory.LocalField.artinCharacter_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:00:32.992379+00:00
-- url     : https://prove2.me/theorems/53320d65-d8bb-568e-9b07-9bb55d0b1ee7
-- title:
--   Local Field: artin Character one
-- statement:
--   The Local Field construction uses the artin Character one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L219-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L219-L223

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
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
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]

theorem GroundTheory.LocalField.artinCharacter_one :
    artinCharacter K L 1 = ((residueDegree K L * differentExponent K L : ℕ) : ℤ) := by sorry
