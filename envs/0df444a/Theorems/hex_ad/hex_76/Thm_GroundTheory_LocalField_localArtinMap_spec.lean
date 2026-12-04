-- Prove2me | Theorems.hex_ad.hex_76.Thm_GroundTheory_LocalField_localArtinMap_spec
-- name    : GroundTheory.LocalField.localArtinMap_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:46.971073+00:00
-- url     : https://prove2.me/theorems/ad765efe-ecac-53c2-b77f-c768dcd2f40f
-- title:
--   Local Field: local Artin Map spec
-- statement:
--   The Local Field construction uses the local Artin Map spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MainTheorem.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/MainTheorem.lean#L18-L28

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_79.hex_20.Def_GroundTheory_LocalFields_LocalArtinCompletion
import Definitions.hex_63.hex_ce.Def_GroundTheory_LocalFields_LocalArtinFunctoriality
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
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
open ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.localArtinMap_spec :
    Continuous (localArtinMap K Ω) ∧
      (∀ π : Kˣ, ord (π : K) = 1 →
        restrictAb (maximalUnramifiedExtension K Ω) maximalUnramifiedExtension_le_maximalAbelianExtension
          (localArtinMap K Ω π) = maximalUnramifiedExtensionFrobenius K Ω) ∧
      ∀ (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L],
        ((restrictAb L (le_maximalAbelianExtension L)).comp (localArtinMap K Ω)).ker =
            (normUnits K L).range ∧
          Function.Surjective ((restrictAb L (le_maximalAbelianExtension L)).comp (localArtinMap K Ω)) := by sorry
