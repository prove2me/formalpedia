-- Prove2me | Theorems.hex_7e.hex_b9.Thm_GroundTheory_Global_restrictNormalHom_localToGlobal
-- name    : GroundTheory.Global.restrictNormalHom_localToGlobal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:10.677369+00:00
-- url     : https://prove2.me/theorems/7eb9bc58-6cb9-5272-9c49-d8d2b3831f33
-- title:
--   Global: restrict Normal Hom local To Global
-- statement:
--   The Global construction uses the restrict Normal Hom local To Global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L145-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L145-L154

import Mathlib
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom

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
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
variable (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
  [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion
variable [IsGalois K F] [IsGalois K L]

theorem GroundTheory.Global.restrictNormalHom_localToGlobal (T : Gal(w.adicCompletion L/v.adicCompletion K)) :
    AlgEquiv.restrictNormalHom F (localToGlobal v w T) =
      localToGlobal v u (AlgEquiv.restrictNormalHom (u.adicCompletion F) T) := by sorry
