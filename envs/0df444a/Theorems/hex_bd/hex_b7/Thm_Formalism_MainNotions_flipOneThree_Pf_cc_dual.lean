-- Prove2me | Theorems.hex_bd.hex_b7.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_dual
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:43.02606+00:00
-- url     : https://prove2.me/theorems/bdb744e0-d068-5d57-969d-a27eb0dd93a4
-- title:
--   Pf: cc dual
-- statement:
--   The Pf construction uses the cc dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L37-L52

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]

theorem Formalism.MainNotions.flipOneThree.Pf.cc_dual (T : V₁ →ₗ[Kf] V) {M₁ : Submodule O V₁} {M : Submodule O V} {a b c : Kf} (hb : b ≠ 0)
    (hT : ∀ v ∈ M₁, T v ∈ scale b M) {φ : Module.Dual Kf V} (hφ : φ ∈ scale a (dualLat O Kf M)) :
    c • (φ ∘ₗ T) ∈ scale (c * a * b) (dualLat O Kf M₁) := by sorry
