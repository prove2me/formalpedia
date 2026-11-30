-- Prove2me | Theorems.hex_63.hex_7d.Thm_GroundTheory_LocalField_lowerIndex_conj
-- name    : GroundTheory.LocalField.lowerIndex_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:05.546068+00:00
-- url     : https://prove2.me/theorems/637d4b97-67c1-513d-b373-1b73d27d38c5
-- title:
--   Local Field: lower Index conj
-- statement:
--   The Local Field construction uses the lower Index conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorInduced.lean#L15-L17

import Mathlib
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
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

theorem GroundTheory.LocalField.lowerIndex_conj (σ τ : L ≃ₐ[K] L) : lowerIndex K L (τ * σ * τ⁻¹) = lowerIndex K L σ := by sorry
