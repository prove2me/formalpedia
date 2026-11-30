-- Prove2me | Theorems.hex_7d.hex_18.Thm_GlobalTheory_Et_Model_galMap_geomMap
-- name    : GlobalTheory.Et.Model.galMap_geomMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:40.585247+00:00
-- url     : https://prove2.me/theorems/7d184226-fe4f-52bd-8c5e-81552080d805
-- title:
--   Model: gal Map geom Map
-- statement:
--   The Model construction uses the gal Map geom Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CohomZeroEquivContinuous.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CohomZeroEquivContinuous.lean#L12-L17

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomZeroEquivContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Model
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]

theorem GlobalTheory.Et.Model.galMap_geomMap {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
    (u : X ⟶ Y) (hu : u ≫ q = p) (σ : Ω ≃ₐ[k] Ω) :
    galMap Ω p σ ≫ geomMap Ω p u hu = geomMap Ω p u hu ≫ galMap Ω q σ := by sorry
