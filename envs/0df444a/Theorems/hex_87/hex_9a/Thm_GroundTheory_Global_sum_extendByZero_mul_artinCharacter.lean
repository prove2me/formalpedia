-- Prove2me | Theorems.hex_87.hex_9a.Thm_GroundTheory_Global_sum_extendByZero_mul_artinCharacter
-- name    : GroundTheory.Global.sum_extendByZero_mul_artinCharacter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:13.780998+00:00
-- url     : https://prove2.me/theorems/879ad77b-e2fe-52ca-909e-8d43cef4cf23
-- title:
--   Global: sum extend By Zero mul artin Character
-- statement:
--   The Global construction uses the sum extend By Zero mul artin Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L153-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L153-L187

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
  (u : HeightOneSpectrum (𝓞 (fixedField H))) (w : HeightOneSpectrum (𝓞 L))
variable [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion

theorem GroundTheory.Global.sum_extendByZero_mul_artinCharacter (χ : H → ℂ) :
    ∑ T : Gal(w.adicCompletion L/v.adicCompletion K),
        extendByZero H χ (localToGlobal v w T) *
          (artinCharacter (v.adicCompletion K) (w.adicCompletion L) T : ℂ) =
      ∑ S : Gal(w.adicCompletion L/u.adicCompletion (fixedField H)),
        χ ((fixedFieldMulEquiv H).symm (localToGlobal u w S)) *
          (artinCharacter (v.adicCompletion K) (w.adicCompletion L)
            (S.restrictScalars (v.adicCompletion K)) : ℂ) := by sorry
