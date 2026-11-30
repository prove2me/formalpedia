-- Prove2me | Theorems.hex_ab.hex_c3.Thm_GroundTheory_LocalField_swanConductor_eq_charSwanConductor
-- name    : GroundTheory.LocalField.swanConductor_eq_charSwanConductor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:54.883258+00:00
-- url     : https://prove2.me/theorems/abc3f7e4-b213-5ddb-ab36-1bc34083ea62
-- title:
--   Local Field: swan Conductor eq char Swan Conductor
-- statement:
--   The Local Field construction uses the swan Conductor eq char Swan Conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L369-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L369-L416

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GroundTheory.LocalField.swanConductor_eq_charSwanConductor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    (swanConductor ρ : ℂ) = charSwanConductor K L ρ.character := by sorry
